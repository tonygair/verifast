//! Soundness: the preprocessor changes the text of the program, and VeriFast verifies the result. This module checks, going by
//! what rustc made of that result, that each change has the meaning that VeriFast gives it:
//! - `crate::VeriFast_ghost_command();`, the tag of a ghost command, is a statement. (It is not, for example, in
//!   `return /*@ .. @*/ f();`, where it would take the place of `f()`.)
//! - `e.VeriFast_ghost_tail_n()`, the tag of a ghost command after the expression `e`, has the value of `e`, where the program
//!   uses the value of `e`. (In `&mut x /*@ .. @*/;`, it would make a reference to a copy of x.) And the temporary values in `e` live as
//!   long as in the program. (In `let x = (&mut f(), 0);`, the result of `f` lives as long as x. With a tag, it would be dropped after the `let`.)
//! - `VeriFast_alloc::<T, _, _>(alloc, Layout::new::<T>)`, for `alloc(Layout::new::<T>()) as *mut T`, and
//!   `VF_free(dealloc, p as *mut u8, Layout::new::<T>)`, for `dealloc(p as *mut u8, Layout::new::<T>())`: the fns are those of the
//!   standard library.
//! The preprocessor itself checks where the changes are in the token stream (see `check_uses` there).

use crate::Helpers;
use rustc_hir as hir;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::Span;

const NOT_A_STATEMENT: &str =
    "A ghost command is not supported here: without VeriFast, the code before it and after it is one statement";
const PLACE_USED: &str =
    "A ghost command is not supported after this expression: the code uses the place, not its value. Put it after the statement";
const TEMPORARY_BORROWED: &str =
    "A ghost command is not supported after this expression: it borrows a temporary value, which can live longer than VeriFast would take it to. Put it after the statement";
const BINDER_OPERAND: &str =
    "A ghost command with a binder |x| is not supported after an operand of an operator (unary, binary, &&, ||, *, &, as, or =): x would be bound to the operand, not to the whole expression, and after && or || the ghost command might not run. Put the expression in parentheses: (a + b) /*@ |x| .. @*/";
const NOT_STD_ALLOC: &str = "VeriFast takes this for a call of std::alloc::alloc with std::alloc::Layout::new, but it is not";
const NOT_STD_DEALLOC: &str = "VeriFast takes this for a call of std::alloc::dealloc with std::alloc::Layout::new, but it is not";
const ALLOC_OPERAND: &str = "An allocation of this form is not supported as the operand of a unary operator";

/// The helper fns that stand for calls of fns of the standard library.
#[derive(Clone, Copy, PartialEq)]
pub enum AllocHelper {
    Alloc,
    Free,
}

/// Which such helper fn, if any, a fn is. Only the preprocessor's helpers can have these names (see `Helpers::reserved_names`).
pub fn alloc_helper<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<AllocHelper> {
    if !def_id.is_local() || tcx.def_kind(def_id) != hir::def::DefKind::Fn {
        return None;
    }
    match tcx.item_name(def_id).as_str() {
        "VeriFast_alloc" => Some(AllocHelper::Alloc),
        "VF_free" => Some(AllocHelper::Free),
        _ => None,
    }
}

/// The type T that the memory is for, given the generic arguments of a use of such a helper fn.
pub fn allocated_ty<'tcx>(helper: AllocHelper, args: ty::GenericArgsRef<'tcx>) -> Option<Ty<'tcx>> {
    match helper {
        AllocHelper::Alloc => args.get(0)?.as_type(),
        AllocHelper::Free => match args.get(1)?.as_type()?.kind() {
            ty::FnDef(_, new_args) => new_args.skip_binder().get(0)?.as_type(),
            _ => None,
        },
    }
}

/// Whether `ty` is the type of the fn `name` of the module `alloc` of the crate alloc of the standard library.
fn is_std_alloc_fn<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, name: &str) -> bool {
    let ty::FnDef(def_id, _) = ty.kind() else { return false };
    crate::is_sysroot_crate(tcx, def_id.krate)
        && tcx.crate_name(def_id.krate).as_str() == "alloc"
        && tcx.def_path(*def_id).to_string_no_crate_verbose() == format!("::alloc::{name}")
}

/// Whether `ty` is the type of `Layout::new::<T>` of the standard library.
fn is_std_layout_new<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let ty::FnDef(def_id, _) = ty.kind() else { return false };
    tcx.item_name(*def_id).as_str() == "new"
        && tcx.inherent_impl_of_assoc(*def_id).is_some_and(|impl_did| {
            tcx.type_of(impl_did).skip_binder().ty_adt_def().is_some_and(|adt_def| {
                let did = adt_def.did();
                crate::is_sysroot_crate(tcx, did.krate)
                    && tcx.crate_name(did.krate).as_str() == "core"
                    && tcx.def_path(did).to_string_no_crate_verbose() == "::alloc::layout::Layout"
            })
        })
}

/// SOUNDNESS (G417): whether `expr` borrows a temporary value that lives longer if `expr` is the initializer of a `let`, or is in certain places in
/// it. A method call, such as a tag, is not such a place. This goes by the form of the expression, like `record_rvalue_scope_if_borrow_expr` in
/// rustc_hir_analysis/src/check/region.rs. To be on the safe side, it does not look at where `expr` is, nor at the type of the temporary value.
fn borrows_extended_temporary(expr: &hir::Expr<'_>) -> bool {
    use hir::ExprKind;
    match expr.kind {
        ExprKind::AddrOf(_, _, operand) => borrows_extended_temporary(operand) || is_based_on_temporary(operand),
        ExprKind::Struct(_, fields, _) => fields.iter().any(|field| borrows_extended_temporary(field.expr)),
        ExprKind::Array(exprs) | ExprKind::Tup(exprs) => exprs.iter().any(borrows_extended_temporary),
        // `Some(&f())`
        ExprKind::Call(func, args) => {
            let is_constructor = matches!(func.kind, ExprKind::Path(hir::QPath::Resolved(_, path))
                if matches!(path.res, hir::def::Res::SelfCtor(_) | hir::def::Res::Def(hir::def::DefKind::Ctor(..), _)));
            is_constructor && args.iter().any(borrows_extended_temporary)
        }
        ExprKind::Cast(operand, _) | ExprKind::Type(operand, _) | ExprKind::DropTemps(operand) => borrows_extended_temporary(operand),
        ExprKind::Block(block, _) => {
            block.expr.is_some_and(borrows_extended_temporary)
                || block.stmts.iter().any(|stmt| matches!(stmt.kind, hir::StmtKind::Let(local) if local.super_.is_some()))
        }
        ExprKind::If(_, then, otherwise) => borrows_extended_temporary(then) || otherwise.is_some_and(borrows_extended_temporary),
        ExprKind::Match(_, arms, _) => arms.iter().any(|arm| borrows_extended_temporary(arm.body)),
        _ => false,
    }
}

/// Whether the operand of a `&` is a temporary value or a part of one, rather than (a part of) a variable.
fn is_based_on_temporary(expr: &hir::Expr<'_>) -> bool {
    use hir::ExprKind;
    match expr.kind {
        ExprKind::Unary(hir::UnOp::Deref, base) | ExprKind::Field(base, _) | ExprKind::Index(base, _, _) => is_based_on_temporary(base),
        ExprKind::Path(hir::QPath::Resolved(_, path)) => {
            !matches!(path.res, hir::def::Res::Local(_) | hir::def::Res::Def(hir::def::DefKind::Static { .. }, _))
        }
        _ => true,
    }
}

/// Finds the changes whose meaning is not the one that VeriFast gives them.
pub struct RewriteVisitor<'tcx, 'b> {
    pub tcx: TyCtxt<'tcx>,
    pub helpers: &'b Helpers,
    pub errors: Vec<(Span, &'static str)>,
}

impl<'tcx, 'b> RewriteVisitor<'tcx, 'b> {
    fn typeck(&self, expr: &hir::Expr<'tcx>) -> &'tcx ty::TypeckResults<'tcx> {
        self.tcx.typeck(self.tcx.hir_enclosing_body_owner(expr.hir_id))
    }

    /// Whether the code uses the value of `expr`, rather than the place that it may stand for.
    fn is_value_use(&self, expr: &'tcx hir::Expr<'tcx>) -> bool {
        use hir::ExprKind;
        let is = |e: &hir::Expr<'_>| e.hir_id == expr.hir_id;
        match self.tcx.parent_hir_node(expr.hir_id) {
            hir::Node::LetStmt(stmt) => {
                matches!(stmt.pat.kind, hir::PatKind::Binding(hir::BindingMode(hir::ByRef::No, _), _, _, None))
            }
            hir::Node::Stmt(_) | hir::Node::Block(_) | hir::Node::Arm(_) => true,
            hir::Node::ExprField(_) => true,
            hir::Node::Expr(parent) => {
                let is_overloaded = self.typeck(parent).is_method_call(parent);
                match parent.kind {
                    ExprKind::Ret(_) | ExprKind::Break(..) | ExprKind::Call(..) | ExprKind::Tup(_) | ExprKind::Array(_) => true,
                    ExprKind::Repeat(..) | ExprKind::Cast(..) => true,
                    ExprKind::MethodCall(_, receiver, _, _) => !is(receiver),
                    ExprKind::Assign(_, value, _) => is(value),
                    ExprKind::AssignOp(_, _, value) => is(value) && !is_overloaded,
                    // SOUNDNESS (G417): `*b` does not move b, also if b is a Box.
                    ExprKind::Unary(hir::UnOp::Deref, _) => {
                        let owner = self.tcx.hir_enclosing_body_owner(expr.hir_id);
                        let typing_env = ty::TypingEnv::post_analysis(self.tcx, owner);
                        !is_overloaded && self.tcx.type_is_copy_modulo_regions(typing_env, self.typeck(expr).expr_ty(expr))
                    }
                    ExprKind::Binary(..) | ExprKind::Unary(..) => !is_overloaded,
                    _ => false,
                }
            }
            // The body of a closure or a constant
            hir::Node::AnonConst(_) | hir::Node::ConstBlock(_) => true,
            _ => matches!(self.tcx.parent_hir_node(expr.hir_id), hir::Node::Item(_)),
        }
    }

    fn check_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        match expr.kind {
            hir::ExprKind::Call(func, _) => {
                let ty::FnDef(def_id, args) = self.typeck(expr).expr_ty(func).kind() else { return };
                if !def_id.is_local() || !self.helpers.is_item(self.tcx.def_span(*def_id)) {
                    return;
                }
                let parent = self.tcx.parent_hir_node(expr.hir_id);
                let Some(helper) = alloc_helper(self.tcx, *def_id) else {
                    let is_fine = match parent {
                        hir::Node::Stmt(stmt) => matches!(stmt.kind, hir::StmtKind::Semi(_)),
                        // `return /*@ .. @*/;`: there is no other value that the tag takes the place of.
                        hir::Node::Expr(e) => {
                            matches!(e.kind, hir::ExprKind::Ret(_) | hir::ExprKind::Break(..))
                                && self.helpers.uses_before_end.contains(&expr.span.lo())
                        }
                        _ => false,
                    };
                    if !is_fine {
                        self.errors.push((expr.span, NOT_A_STATEMENT));
                    }
                    return;
                };
                let args = args.skip_binder();
                let arg_ty = |i: usize| args.get(i).and_then(|arg: &ty::GenericArg<'tcx>| arg.as_type());
                let (f, name, new, message) = match helper {
                    AllocHelper::Alloc => (arg_ty(1), "alloc", arg_ty(2), NOT_STD_ALLOC),
                    AllocHelper::Free => (arg_ty(0), "dealloc", arg_ty(1), NOT_STD_DEALLOC),
                };
                let is_std = f.is_some_and(|f| is_std_alloc_fn(self.tcx, f, name))
                    && new.is_some_and(|new| is_std_layout_new(self.tcx, new));
                if !is_std {
                    self.errors.push((expr.span, message));
                }
                // `alloc(..) as *mut T` has another precedence than the call that replaces it.
                if helper == AllocHelper::Alloc
                    && matches!(parent, hir::Node::Expr(e) if matches!(e.kind, hir::ExprKind::Unary(..) | hir::ExprKind::AddrOf(..)))
                {
                    self.errors.push((expr.span, ALLOC_OPERAND));
                }
            }
            hir::ExprKind::MethodCall(_, receiver, _, _) => {
                let Some(def_id) = self.typeck(expr).type_dependent_def_id(expr.hir_id) else { return };
                if !def_id.is_local() || !self.helpers.is_item(self.tcx.def_span(def_id)) {
                    return;
                }
                if receiver.is_place_expr(|_| false) && !self.is_value_use(expr) {
                    self.errors.push((receiver.span, PLACE_USED));
                }
                if borrows_extended_temporary(receiver) {
                    self.errors.push((receiver.span, TEMPORARY_BORROWED));
                }
                // `-a /*@ |x| .. @*/` is `-a.VeriFast_ghost_tail_n()`: x would be the operand a, not the value of -a. And after
                // `c && g()`, the ghost command would run only when c is true.
                let parent_is_operator = match self.tcx.parent_hir_node(expr.hir_id) {
                    hir::Node::Expr(parent) => matches!(
                        parent.kind,
                        hir::ExprKind::Unary(..)
                            | hir::ExprKind::Binary(..)
                            | hir::ExprKind::AddrOf(..)
                            | hir::ExprKind::Cast(..)
                            | hir::ExprKind::Type(..)
                            | hir::ExprKind::Assign(..)
                            | hir::ExprKind::AssignOp(..)
                    ),
                    _ => false,
                };
                if parent_is_operator && self.helpers.binder_tag_ends.contains(&expr.span.hi()) {
                    self.errors.push((receiver.span, BINDER_OPERAND));
                }
            }
            _ => {}
        }
    }
}

impl<'tcx, 'b> hir::intravisit::Visitor<'tcx> for RewriteVisitor<'tcx, 'b> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) {
        // The helpers themselves need no check.
        if !self.helpers.is_item(item.span) {
            hir::intravisit::walk_item(self, item);
        }
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        self.check_expr(expr);
        hir::intravisit::walk_expr(self, expr);
    }
}
