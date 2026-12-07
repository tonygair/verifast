//! Soundness: code that VeriFast does not verify, but that other code relies on.
//!
//! The initializers of constants and statics (and the bodies of inline constants) are not verified. rustc evaluates them, and
//! checks that the result is valid for its type, but not more than that. So, unless it is harmless, refuse
//! - unsafe code in an initializer: it can, for example, transmute a fn with a precondition to a safe `fn()`. It is harmless if
//!   being valid is all that the type of the constant or static asks for (see `is_plain`).
//! - a closure in an initializer, whose body is not verified either.
//! - code in an initializer that makes or changes a value of a struct or enum of this crate by its fields. For a struct whose
//!   own is false by default, it is always refused (G354): fns that take such a value are verified with that own. Otherwise it
//!   is harmless unless there is an explicit type predicate (e.g. `<S>.own`), so the translator decides.
//! Also refuse
//! - an item with a symbol name that is not mangled, or in a section of its own choice: it can be an entry point, or take the
//!   place of a fn that other code calls,
//! - a foreign item that is declared safe, and global or naked assembly code: nobody verifies them.

use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::Span;

const UNSAFE: &str = "Unsafe code is not supported in the initializer of a constant or static of this type: VeriFast does not verify it";
const CLOSURE: &str = "A closure is not supported in the initializer of a constant or static: VeriFast does not verify it";
const PRIVATE_FIELDS: &str = "The initializer of a constant or static cannot make or change a value of a struct without public fields by its fields: VeriFast does not verify it, so nothing shows that the value satisfies the struct's own. Use a const fn.";
const SYMBOL: &str = "An item with its own symbol name or section is not supported: it can be called in ways that VeriFast does not check";
const SAFE_FOREIGN: &str = "A foreign item that is declared safe is not supported: VeriFast cannot check that it is";
const ASSEMBLY: &str = "Global and naked assembly code is not supported";

#[derive(Default)]
pub struct UnverifiedCode {
    /// What is refused, with the reason.
    pub errors: Vec<(Span, &'static str)>,
    /// The structs and enums of this crate of which an initializer makes or changes a value by its fields. Not those that
    /// are refused whatever their type predicates are.
    pub adts: Vec<(DefId, Span)>,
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
    fn add_local_adt(&mut self, tcx: TyCtxt<'_>, did: DefId, span: Span) {
        if default_own_is_false(tcx, did) {
            self.errors.push((span, PRIVATE_FIELDS));
        } else {
            self.adts.push((did, span));
        }
    }
}

/// Whether a value of this type can be relied on for no more than rustc checks for the result of an initializer: a number,
/// bool or char, or something made of these only. A struct of another crate can ask for more than that if it has private
/// fields, e.g. Layout. But if it has only one field, e.g. NonZero, the range of that field is what rustc checks.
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
        ty::Adt(adt_def, args) => {
            if adt_def.did().is_local() {
                local_adts.push(adt_def.did());
            }
            let is_ok_shape = adt_def.did().is_local()
                || (adt_def.is_struct() && adt_def.all_fields().count() <= 1)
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
                self.result.add_local_adt(self.tcx, adt_def.did(), span);
            }
        }
    }

    /// `expr` is a place that is changed, or that a mutable reference or raw pointer is made to.
    fn add_changed_place(&mut self, mut expr: &'tcx hir::Expr<'tcx>) {
        loop {
            match expr.kind {
                hir::ExprKind::Field(base, _) => {
                    self.add_adt(self.typeck.expr_ty_adjusted(base).peel_refs(), expr.span);
                    self.add_adt(self.typeck.expr_ty(base).peel_refs(), expr.span);
                    expr = base;
                }
                hir::ExprKind::Index(base, _, _) | hir::ExprKind::Unary(hir::UnOp::Deref, base) => expr = base,
                _ => return,
            }
        }
    }
}

impl<'tcx, 'b> hir::intravisit::Visitor<'tcx> for InitializerVisitor<'tcx, 'b> {
    fn visit_block(&mut self, block: &'tcx hir::Block<'tcx>) {
        let is_unsafe = matches!(block.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided));
        if is_unsafe && !block.span.allows_unsafe() {
            if self.is_plain {
                for did in &self.local_adts {
                    self.result.add_local_adt(self.tcx, *did, block.span);
                }
            } else {
                self.result.errors.push((block.span, UNSAFE));
            }
        }
        hir::intravisit::walk_block(self, block);
    }

    fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
        // A `ref mut` binding in a pattern, also an implicit one, can give access to the fields.
        if let hir::PatKind::Struct(..) | hir::PatKind::TupleStruct(..) = pat.kind {
            self.add_adt(self.typeck.pat_ty(pat).peel_refs(), pat.span);
        }
        hir::intravisit::walk_pat(self, pat);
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
            hir::ExprKind::Assign(place, ..) | hir::ExprKind::AssignOp(_, place, _) => self.add_changed_place(place),
            hir::ExprKind::AddrOf(_, hir::Mutability::Mut, place) => self.add_changed_place(place),
            hir::ExprKind::MethodCall(_, receiver, _, _) => {
                let is_mut_borrow = self.typeck.expr_adjustments(receiver).iter().any(|adjustment| {
                    matches!(adjustment.target.kind(), ty::Ref(_, _, hir::Mutability::Mut))
                });
                if is_mut_borrow {
                    self.add_changed_place(receiver);
                }
            }
            _ => {}
        }
        hir::intravisit::walk_expr(self, expr);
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
        let mut visitor = InitializerVisitor { tcx, typeck, is_plain, local_adts, result: &mut result };
        hir::intravisit::Visitor::visit_body(&mut visitor, body);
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
