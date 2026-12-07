//! Soundness: code that VeriFast does not verify, but that other code relies on.
//!
//! The initializers of constants and statics (and the bodies of inline constants) are not verified. rustc evaluates them, and
//! checks that the result is valid for its type, but not more than that. So, unless it is harmless, refuse
//! - unsafe code in an initializer: it can, for example, transmute a fn with a precondition to a safe `fn()`. It is harmless if
//!   being valid is all that the type of the constant or static asks for (see `is_plain`).
//! - a closure in an initializer, whose body is not verified either.
//! - code in an initializer that makes a value of a struct or enum of this crate by its fields, or uses a field of one: changes
//!   it, borrows it, or takes a value out that the own of the struct may say nothing about. Only reading a number, bool or char
//!   is fine. For a struct whose own is false by default, it is harmful (G354): fns that take such a value are verified with
//!   that own. Otherwise it is harmless unless there is an explicit type predicate (e.g. `<S>.own`). In both cases, only making
//!   a value is harmless if that predicate is `<S>.own(t, s) = true`. So the translator decides. The uses of fields are looked
//!   up in the MIR, where patterns, method calls and the like all have the same form.
//! If the constant or static is plain, with no struct or enum of this crate in it, nothing else can come out of its initializer,
//! so only closures are refused there.
//! Also refuse
//! - an item with a symbol name that is not mangled, or in a section of its own choice: it can be an entry point, or take the
//!   place of a fn that other code calls,
//! - a foreign item that is declared safe, and global or naked assembly code: nobody verifies them.

use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::visit::{NonMutatingUseContext, PlaceContext, Visitor as _};
use rustc_middle::mir::{self, ProjectionElem};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::{Span, Symbol};

const UNSAFE: &str = "Unsafe code is not supported in the initializer of a constant or static of this type: VeriFast does not verify it";
const CLOSURE: &str = "A closure is not supported in the initializer of a constant or static: VeriFast does not verify it";
const SYMBOL: &str = "An item with its own symbol name or section is not supported: it can be called in ways that VeriFast does not check";
const SAFE_FOREIGN: &str = "A foreign item that is declared safe is not supported: VeriFast cannot check that it is";
const ASSEMBLY: &str = "Global and naked assembly code is not supported";

#[derive(Default)]
pub struct UnverifiedCode {
    /// What is refused, with the reason.
    pub errors: Vec<(Span, &'static str)>,
    /// The structs and enums of this crate of which an initializer makes a value by its fields, or uses a field
    pub adts: Vec<InitializerAdt>,
}

/// See vf_mir.capnp.
pub struct InitializerAdt {
    pub did: DefId,
    pub span: Span,
    pub own_is_false_by_default: bool,
    pub is_fine_if_own_is_true: bool,
}

/// Whether the translator gives this struct an own that is false if none is written. This must agree with
/// `has_public_fields` and `others_can_make_it` there. A type that is private counts too: a constant can hand out a value
/// of it as a `dyn Trait`.
fn default_own_is_false(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let adt_def = tcx.adt_def(did);
    let is_public_without_fields = tcx.visibility(did).is_public() && adt_def.all_fields().count() == 0;
    adt_def.is_struct() && !is_public_without_fields && !adt_def.all_fields().any(|field| field.vis.is_public())
}

impl UnverifiedCode {
    fn add_local_adt(&mut self, tcx: TyCtxt<'_>, did: DefId, span: Span, is_only_made: bool) {
        self.adts.push(InitializerAdt {
            did,
            span,
            own_is_false_by_default: default_own_is_false(tcx, did),
            // The translator looks for the predicate by the type's path. A type inside a fn f can have the same path as one in a module f.
            is_fine_if_own_is_true: is_only_made && tcx.def_kind(tcx.parent(did)) == DefKind::Mod && !tcx.def_span(did).from_expansion(),
        });
    }
}

/// Whether this is core's NonZero. What it asks for is a range, which rustc checks.
fn is_non_zero(tcx: TyCtxt<'_>, did: DefId) -> bool {
    tcx.is_diagnostic_item(Symbol::intern("NonZero"), did) && tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == did.krate)
}

/// Whether a value of this type can be relied on for no more than rustc checks for the result of an initializer: a number,
/// bool or char, or something made of these only. A struct of another crate can ask for more than that if it has a private
/// field, also if that is its only one (G354): e.g. OwnedFd, or a token that nobody can make. NonZero is an exception.
/// The structs and enums of this crate in the type can have explicit type predicates; they are added to `local_adts`.
fn is_plain<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize, local_adts: &mut Vec<DefId>) -> bool {
    if depth == 0 {
        return false;
    }
    match ty.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Never => true,
        ty::Pat(base_ty, _) => is_plain(tcx, *base_ty, depth - 1, local_adts), // E.g. a range of numbers; rustc checks it.
        ty::Array(elem_ty, _) => is_plain(tcx, *elem_ty, depth - 1, local_adts),
        ty::Tuple(tys) => tys.iter().all(|ty| is_plain(tcx, ty, depth - 1, local_adts)),
        ty::Adt(adt_def, args) if is_non_zero(tcx, adt_def.did()) => is_plain(tcx, args.type_at(0), depth - 1, local_adts),
        ty::Adt(adt_def, args) => {
            if adt_def.did().is_local() {
                local_adts.push(adt_def.did());
            }
            let is_ok_shape = adt_def.did().is_local()
                || (adt_def.is_struct() && tcx.visibility(adt_def.did()).is_public() && adt_def.all_fields().all(|field| field.vis.is_public()))
                || (adt_def.is_enum() && adt_def.all_fields().count() == 0);
            !adt_def.is_union()
                && is_ok_shape
                && adt_def.all_fields().all(|field| {
                    let field_ty = field.ty(tcx, args);
                    !field_ty.skip_normalization().has_param()
                        && tcx
                            .try_normalize_erasing_regions(ty::TypingEnv::fully_monomorphized(), field_ty)
                            .is_ok_and(|field_ty| is_plain(tcx, field_ty, depth - 1, local_adts))
                })
        }
        _ => false,
    }
}

struct InitializerVisitor<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx ty::TypeckResults<'tcx>,
    is_plain: bool,
    local_adts: Vec<DefId>, // See `is_plain`.
    result:&'b mut UnverifiedCode,
}

impl<'tcx, 'b> InitializerVisitor<'tcx, 'b> {
    fn add_adt(&mut self, ty: Ty<'tcx>, span: Span) {
        if let Some(adt_def) = ty.ty_adt_def() {
            if adt_def.did().is_local() {
                self.result.add_local_adt(self.tcx, adt_def.did(), span, true);
            }
        }
    }
}

impl<'tcx, 'b> hir::intravisit::Visitor<'tcx> for InitializerVisitor<'tcx, 'b> {
    fn visit_block(&mut self, block: &'tcx hir::Block<'tcx>) {
        let is_unsafe = matches!(block.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided));
        // SOUNDNESS (G261): #[allow_internal_unsafe] only tells rustc's lints that the unsafe code in a macro's output is fine. Trust that for the macros
        // of the standard library, and not for others.
        let is_from_std = || {
            let macro_def_id = block.span.ctxt().outer_expn_data().macro_def_id;
            block.span.allows_unsafe() && macro_def_id.is_some_and(|did| crate::is_sysroot_crate(self.tcx, did.krate))
        };
        if is_unsafe && !is_from_std() {
            if self.is_plain {
                for did in &self.local_adts {
                    self.result.add_local_adt(self.tcx, *did, block.span, true);
                }
            } else {
                self.result.errors.push((block.span, UNSAFE));
            }
        }
        hir::intravisit::walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        match expr.kind {
            hir::ExprKind::Closure(_) => self.result.errors.push((expr.span, CLOSURE)),
            hir::ExprKind::Struct(..) => self.add_adt(self.typeck.expr_ty(expr), expr.span),
            hir::ExprKind::Path(ref qpath) => {
                if let Res::Def(DefKind::Ctor(..), _) | Res::SelfCtor(_) = self.typeck.qpath_res(qpath, expr.hir_id) {
                    let ty = self.typeck.expr_ty(expr);
                    let ty = if ty.is_fn() { ty.fn_sig(self.tcx).output().skip_binder() } else { ty };
                    self.add_adt(ty, expr.span);
                }
            }
            _ => {}
        }
        hir::intravisit::walk_expr(self, expr);
    }
}

struct FieldUseVisitor<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    body: &'b mir::Body<'tcx>,
    result: &'b mut UnverifiedCode,
}

impl<'tcx, 'b> mir::visit::Visitor<'tcx> for FieldUseVisitor<'tcx, 'b> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, context: PlaceContext, location: mir::Location) {
        use NonMutatingUseContext::*;
        let is_only_read = match context {
            PlaceContext::NonUse(_) | PlaceContext::NonMutatingUse(Inspect) => return, // Inspect: which variant, or the length
            PlaceContext::NonMutatingUse(Copy | Move | SharedBorrow) => true,
            _ => false,
        };
        let is_scalar = matches!(place.ty(self.body, self.tcx).ty.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_));
        let mut adts = Vec::new();
        let mut goes_through_pointer = false; // That pointer is itself a value of a field.
        for (base, elem) in place.iter_projections() {
            match elem {
                ProjectionElem::Field(..) => match base.ty(self.body, self.tcx).ty.kind() {
                    ty::Adt(adt_def, _) if adt_def.did().is_local() => adts.push(adt_def.did()),
                    _ => {}
                },
                ProjectionElem::Deref if !adts.is_empty() => goes_through_pointer = true,
                _ => {}
            }
        }
        if is_only_read && is_scalar && !goes_through_pointer {
            return;
        }
        let span = self.body.source_info(location).span;
        for did in adts {
            self.result.add_local_adt(self.tcx, did, span, false);
        }
    }
}

pub fn find_unverified_code<'tcx>(tcx: TyCtxt<'tcx>, is_helper: impl Fn(Span) -> bool) -> UnverifiedCode {
    let mut result = UnverifiedCode::default();
    for def_id in tcx.hir_body_owners() {
        match tcx.hir_body_owner_kind(def_id) {
            hir::BodyOwnerKind::Const { .. } | hir::BodyOwnerKind::Static(_) => {}
            _ => continue,
        }
        let typeck = tcx.typeck(def_id);
        let body = tcx.hir_body_owned_by(def_id);
        let ty = typeck.expr_ty(body.value);
        let mut local_adts = Vec::new();
        let is_plain = is_plain(tcx, ty, 16, &mut local_adts);
        let only_plain_comes_out = is_plain && local_adts.is_empty();
        let adts_count = result.adts.len();
        let mut visitor = InitializerVisitor { tcx, typeck, is_plain, local_adts, result: &mut result };
        hir::intravisit::Visitor::visit_body(&mut visitor, body);
        if only_plain_comes_out {
            result.adts.truncate(adts_count);
            continue;
        }
        // The MIR of a trivial constant, such as a number, is not available, and it uses no field.
        if !tcx.is_trivial_const(def_id) {
            for body in std::iter::once(tcx.mir_for_ctfe(def_id)).chain(tcx.promoted_mir(def_id).iter()) {
                FieldUseVisitor { tcx, body, result: &mut result }.visit_body(body);
            }
        }
    }
    for def_id in tcx.hir_crate_items(()).definitions() {
        let span = tcx.def_span(def_id);
        let is_foreign = tcx.is_foreign_item(def_id);
        match tcx.def_kind(def_id) {
            DefKind::GlobalAsm => result.errors.push((span, ASSEMBLY)),
            DefKind::Fn if is_foreign => {
                if tcx.fn_sig(def_id).skip_binder().safety() == hir::Safety::Safe {
                    result.errors.push((span, SAFE_FOREIGN));
                }
            }
            DefKind::Static { safety, .. } if is_foreign => {
                if safety == hir::Safety::Safe {
                    result.errors.push((span, SAFE_FOREIGN));
                }
            }
            DefKind::Fn | DefKind::AssocFn | DefKind::Static { .. } if !is_helper(span) => {
                let attrs = tcx.codegen_fn_attrs(def_id);
                let has_flag = |flag| attrs.flags.contains(flag);
                if has_flag(CodegenFnAttrFlags::NAKED) {
                    result.errors.push((span, ASSEMBLY));
                }
                if has_flag(CodegenFnAttrFlags::NO_MANGLE)
                    || has_flag(CodegenFnAttrFlags::RUSTC_STD_INTERNAL_SYMBOL)
                    || has_flag(CodegenFnAttrFlags::EXTERNALLY_IMPLEMENTABLE_ITEM)
                    || attrs.symbol_name.is_some()
                    || attrs.link_section.is_some()
                    || attrs.linkage.is_some()
                {
                    result.errors.push((span, SYMBOL));
                }
            }
            _ => {}
        }
    }
    result
}
