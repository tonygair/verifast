//! Trait bounds on types that VeriFast does not tell apart (G133).
//!
//! VeriFast gives some different Rust types the same type: `UnsafeCell<T>`, `ManuallyDrop<T>` and `T`. So for VeriFast,
//! `<UnsafeCell<u8> as Tr>::A` and `<u8 as Tr>::A` are one type, while for rustc they can be two. `*const T` and `*mut T`, and the fn
//! pointer types, have typeids of their own now (G266), but this check still treats them as if they had not: that only refuses more.
//! What VeriFast proves about a generic item holds only if each projection has one meaning. A caller must therefore not instantiate
//! the item in such a way that a projection it can speak of has a meaning that differs from the one that the projection has
//! elsewhere. An equality `F: Tr<A = u8>` is not needed for that: with `F: Tr` alone, two calls can return different things about
//! `<F as Tr>::A`.
//!
//! The meaning of VeriFast's `<X as Tr>::A` is that of rustc's `<Y as Tr>::A`, for a Y that VeriFast does not tell apart from X:
//! - If there is such a Y without any `UnsafeCell` and `ManuallyDrop` that implements Tr, it is that one. (Otherwise no smart pointer
//!   could be used as one, because `ManuallyDrop<Box<T>>` implements Deref too.) If there is more than one, because of raw pointers,
//!   they must use the same impl.
//! - Otherwise, all such Ys that implement Tr must use the same impl.
//!
//! This module checks that all the trait bounds that a body relies on (those of the fns it mentions, and of the types it mentions)
//! have this meaning: a bound `X: Tr` is refused if X might not use the impl that gives `<X as Tr>::A` its meaning. Since the impl can
//! have where-clauses, and its associated types can be projections themselves, these are checked in the same way, as are the bounds
//! that `X: Tr` implies (those of the supertraits and of the associated types). A bound that follows from the where-clauses of the
//! body itself is accepted, because the body's callers are checked, unless the where-clauses also have the same bound for a type that
//! VeriFast does not tell apart from X.
//!
//! VeriFast's type of a closure consists of a number for the closure's path (G230, G231) and, if its body is not verified, the type and
//! const arguments of the items that it is in (G257). So it does not tell a closure apart from itself with other lifetime arguments of
//! these items, but it does tell it apart from all other types, such as `()`. Since 2026-12-23 a verified closure's type has the type
//! and const arguments too (std_capturing_closure_N_), and `closure_determines_output` relies on them being there.

use crate::vf_mir_builder::VfMirCapnpBuilder;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_infer::infer::{DefineOpaqueTypes, InferCtxt, TyCtxtInferExt};
use rustc_middle::mir::{self, visit::TyContext, visit::Visitor};
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::print::PrintTraitRefExt;
use rustc_middle::ty::{
    self, GenericArg, GenericArgKind, GenericArgsRef, Ty, TyCtxt, TypeFoldable, TypeFolder, TypeSuperFoldable,
    TypeVisitableExt,
};
use rustc_span::{Span, DUMMY_SP};
use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
use rustc_trait_selection::traits::{normalize_param_env_or_error, Obligation, ObligationCause};
use std::collections::HashSet;

const MAX_DEPTH: usize = 64;
const MAX_COUNT: usize = 2000;

/// The first bound that `body` relies on and that must be refused, if any: where, and why.
pub fn problem<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Option<(Span, String)> {
    let def_id = body.source.def_id();
    if let Err(message) = check_impl_fn_clauses(tcx, def_id) {
        return Some((tcx.def_span(def_id), message));
    }
    let mut checker = Checker::new(tcx, ty::TypingEnv::post_analysis(tcx, def_id));
    // The calls whose callee's bounds callee_bounds.rs solves (`real_fn_args`, called for each call of a constant fn item; see
    // encode_fn_call_data in lib.rs): only their where-clauses may rely on the ties of a closure's output.
    for data in body.basic_blocks.iter() {
        if let mir::TerminatorKind::Call { func, .. } = &data.terminator().kind {
            if let Some((callee, args)) = func.const_fn_def() {
                checker.checked_calls.insert((callee, checker.erase(args)));
            }
        }
    }
    let mut visitor = BodyVisitor { body, checker, problem: None };
    visitor.visit_body(body);
    visitor.problem
}

struct BodyVisitor<'tcx, 'b> {
    body: &'b mir::Body<'tcx>,
    checker: Checker<'tcx>,
    problem: Option<(Span, String)>,
}

impl<'tcx, 'b> BodyVisitor<'tcx, 'b> {
    fn check(&mut self, ty: Ty<'tcx>, span: Span) {
        if self.problem.is_none() {
            if let Err(message) = self.checker.check_ty(ty, 0) {
                self.problem = Some((span, message));
            }
        }
    }
}

impl<'tcx, 'b> Visitor<'tcx> for BodyVisitor<'tcx, 'b> {
    fn visit_body(&mut self, body: &mir::Body<'tcx>) {
        // The code first: a problem at a call is easier to understand than one with the type of a temporary.
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            self.visit_basic_block_data(bb, data);
        }
        for (local, decl) in body.local_decls.iter_enumerated() {
            self.visit_local_decl(local, decl);
        }
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: mir::Location) {
        self.check(constant.const_.ty(), constant.span);
        if let mir::Const::Unevaluated(unevaluated, _) = constant.const_ {
            for ty in unevaluated.args.types() {
                self.check(ty, constant.span);
            }
        }
        self.super_const_operand(constant, location);
    }

    fn visit_ty(&mut self, ty: Ty<'tcx>, context: TyContext) {
        let span = match context {
            TyContext::LocalDecl { source_info, .. }
            | TyContext::ReturnTy(source_info)
            | TyContext::YieldTy(source_info)
            | TyContext::ResumeTy(source_info) => source_info.span,
            TyContext::UserTy(span) => span,
            TyContext::Location(location) => self.body.source_info(location).span,
        };
        self.check(ty, span);
    }
}

/// A fn of a trait impl can have where-clauses that the trait's fn does not have, if they follow from those of the trait's fn and
/// those of the impl. Callers through the trait do not know them, so this is where they are checked.
fn check_impl_fn_clauses<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Result<(), String> {
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else { return Ok(()) };
    let Some(trait_fn) = tcx.opt_associated_item(def_id).and_then(|item| item.trait_item_def_id()) else { return Ok(()) };
    let trait_ref = tcx.impl_trait_ref(impl_did).instantiate_identity().skip_norm_wip();
    let trait_to_impl_args = ty::GenericArgs::identity_for_item(tcx, def_id).rebase_onto(tcx, impl_did, trait_ref.args);
    let clauses: Vec<ty::Clause<'tcx>> = tcx
        .clauses_of(impl_did)
        .instantiate_identity(tcx)
        .clauses
        .into_iter()
        .chain(tcx.clauses_of(trait_fn).instantiate_own(tcx, trait_to_impl_args).map(|(clause, _)| clause))
        .map(|clause| clause.skip_norm_wip())
        .collect();
    let param_env = normalize_param_env_or_error(tcx, ty::ParamEnv::new(tcx, clauses), ObligationCause::dummy());
    let typing_env = ty::TypingEnv::new(param_env, ty::TypingMode::non_body_analysis()).with_post_analysis_normalized(tcx);
    let mut checker = Checker::new(tcx, typing_env);
    for (clause, _) in tcx.clauses_of(def_id).instantiate_own_identity() {
        checker.check_clause(clause.skip_norm_wip(), 0)?;
    }
    Ok(())
}

/// Removes every lifetime, also those bound outside the folded value.
struct RegionEraser<'tcx>(TyCtxt<'tcx>);

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for RegionEraser<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.0
    }

    fn fold_region(&mut self, _: ty::Region<'tcx>) -> ty::Region<'tcx> {
        self.0.lifetimes.re_erased
    }
}

fn is_wrapper(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Adt(def, _) if def.is_unsafe_cell() || def.is_manually_drop())
}

/// Removes `UnsafeCell` and `ManuallyDrop`.
struct Unwrapper<'tcx>(TyCtxt<'tcx>);

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Unwrapper<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.0
    }

    fn fold_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        match ty.kind() {
            ty::Adt(_, args) if is_wrapper(ty) => self.fold_ty(args.type_at(0)),
            _ => ty.super_fold_with(self),
        }
    }
}

/// Maps types that VeriFast does not tell apart to the same type.
struct Merger<'tcx>(TyCtxt<'tcx>);

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Merger<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.0
    }

    fn fold_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        match ty.kind() {
            ty::Adt(_, args) if is_wrapper(ty) => self.fold_ty(args.type_at(0)),
            ty::RawPtr(pointee, _) => Ty::new_mut_ptr(self.0, self.fold_ty(*pointee)),
            ty::FnPtr(..) => Ty::new_mut_ptr(self.0, self.0.types.never),
            _ => ty.super_fold_with(self),
        }
    }
}

/// Puts a new inference variable in the place of each occurrence of
/// - a type or const parameter or an alias: these can stand for any type, and for another one, that VeriFast does not tell apart from
///   the first, at each occurrence;
/// - a fn pointer type or a closure: VeriFast might not tell it apart from types that cannot be written as a pattern;
/// - a type that VeriFast does not support;
/// - `()`, if `with_wrappers`, because vf_lookalikes does not handle it then.
struct Generalizer<'tcx, 'i> {
    infcx: &'i InferCtxt<'tcx>,
    with_wrappers: bool,
    params:Vec<(Ty<'tcx>, Ty<'tcx>)>, // the type parameters and their variables
}

impl<'tcx, 'i> TypeFolder<TyCtxt<'tcx>> for Generalizer<'tcx, 'i> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.infcx.tcx
    }

    fn fold_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        match ty.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never | ty::Infer(_) => ty,
            ty::Adt(..) | ty::RawPtr(..) | ty::Ref(..) | ty::Slice(_) | ty::Array(..) => ty.super_fold_with(self),
            ty::Tuple(elems) if !elems.is_empty() || !self.with_wrappers => ty.super_fold_with(self),
            ty::Param(_) => {
                let var = self.infcx.next_ty_var(DUMMY_SP);
                self.params.push((ty, var));
                var
            }
            _ => self.infcx.next_ty_var(DUMMY_SP),
        }
    }

    fn fold_const(&mut self, c: ty::Const<'tcx>) -> ty::Const<'tcx> {
        match c.kind() {
            ty::ConstKind::Value(_) | ty::ConstKind::Infer(_) => c,
            _ => self.infcx.next_const_var(DUMMY_SP),
        }
    }
}

/// Whether VeriFast might give an instance of `ty1` and one of `ty2` the same type. Parameters and aliases can stand for any type.
fn may_coincide<'tcx>(ty1: Ty<'tcx>, ty2: Ty<'tcx>) -> bool {
    let is_open = |ty: Ty<'tcx>| matches!(ty.kind(), ty::Param(_) | ty::Alias(..) | ty::Infer(_));
    if is_wrapper(ty1) {
        let ty::Adt(_, args) = ty1.kind() else { unreachable!() };
        return may_coincide(args.type_at(0), ty2);
    }
    if is_wrapper(ty2) {
        return may_coincide(ty2, ty1);
    }
    if is_open(ty1) || is_open(ty2) {
        return true;
    }
    match (ty1.kind(), ty2.kind()) {
        (ty::RawPtr(ty1, _), ty::RawPtr(ty2, _)) => may_coincide(*ty1, *ty2),
        (ty::Ref(_, ty1, m1), ty::Ref(_, ty2, m2)) => m1 == m2 && may_coincide(*ty1, *ty2),
        (ty::Slice(ty1), ty::Slice(ty2)) => may_coincide(*ty1, *ty2),
        (ty::Array(ty1, n1), ty::Array(ty2, n2)) => may_coincide(*ty1, *ty2) && consts_may_coincide(*n1, *n2),
        (ty::Tuple(tys1), ty::Tuple(tys2)) => {
            tys1.len() == tys2.len() && tys1.iter().zip(tys2.iter()).all(|(ty1, ty2)| may_coincide(ty1, ty2))
        }
        (ty::Adt(def1, args1), ty::Adt(def2, args2)) => def1 == def2 && args_may_coincide(args1, args2),
        (ty::FnPtr(..), ty::FnPtr(..)) | (ty::Dynamic(..), ty::Dynamic(..)) => true,
        (kind1, kind2) => {
            let is_simple = |kind: &ty::TyKind<'tcx>| {
                matches!(kind, ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never)
            };
            if is_simple(kind1) && is_simple(kind2) {
                ty1 == ty2
            } else {
                std::mem::discriminant(kind1) == std::mem::discriminant(kind2)
            }
        }
    }
}

fn consts_may_coincide<'tcx>(c1: ty::Const<'tcx>, c2: ty::Const<'tcx>) -> bool {
    match (c1.kind(), c2.kind()) {
        (ty::ConstKind::Value(_), ty::ConstKind::Value(_)) => c1 == c2,
        _ => true,
    }
}

fn args_may_coincide<'tcx>(args1: GenericArgsRef<'tcx>, args2: GenericArgsRef<'tcx>) -> bool {
    args1.iter().zip(args2.iter()).all(|(arg1, arg2)| match (arg1.kind(), arg2.kind()) {
        (GenericArgKind::Type(ty1), GenericArgKind::Type(ty2)) => may_coincide(ty1, ty2),
        (GenericArgKind::Const(c1), GenericArgKind::Const(c2)) => consts_may_coincide(c1, c2),
        _ => true,
    })
}

struct Checker<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    // What has been checked, or is being checked
    seen_tys: HashSet<Ty<'tcx>>,
    seen_trait_refs: HashSet<ty::TraitRef<'tcx>>,
    /// Whether the trait bound checked next is a where-clause of a called fn itself (or a Fn supertrait that such a bound on a closure
    /// implies). Only there may a closure's `Fn*` bound rely on the ties of its output (see `closure_determines_output`).
    direct: bool,
    /// The (callee, generic args) of the calls of the body whose bounds callee_bounds.rs checks, lifetimes erased
    checked_calls: HashSet<(DefId, GenericArgsRef<'tcx>)>,
}

impl<'tcx> Checker<'tcx> {
    /// The bounds are checked without their lifetimes: these do not matter for which impl is used, or for which types VeriFast does not
    /// tell apart. So the lifetimes in the where-clauses are erased too. Otherwise, rustc cannot choose between where-clauses that only
    /// differ in their lifetimes. See also `env_agrees_on_assoc_tys`.
    fn new(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>) -> Self {
        let mut clauses: Vec<ty::Clause<'tcx>> = Vec::new();
        for clause in typing_env.param_env.caller_bounds() {
            let clause = tcx.erase_and_anonymize_regions(clause);
            if !clauses.contains(&clause) {
                clauses.push(clause);
            }
        }
        let typing_env = ty::TypingEnv::new(ty::ParamEnv::new(tcx, clauses), typing_env.typing_mode());
        Checker { tcx, typing_env, seen_tys: HashSet::new(), seen_trait_refs: HashSet::new(), direct: false, checked_calls: HashSet::new() }
    }

    fn erase<T: TypeFoldable<TyCtxt<'tcx>>>(&self, value: T) -> T {
        if value.has_escaping_bound_vars() {
            value.fold_with(&mut RegionEraser(self.tcx))
        } else {
            self.tcx.erase_and_anonymize_regions(value)
        }
    }

    /// Checks the bounds of the fns and the types that are mentioned in `ty`.
    fn check_ty(&mut self, ty: Ty<'tcx>, depth: usize) -> Result<(), String> {
        let tcx = self.tcx;
        for arg in ty.walk() {
            let Some(ty) = arg.as_type() else { continue };
            let ty = self.erase(ty);
            if !self.seen_tys.insert(ty) {
                continue;
            }
            if depth > MAX_DEPTH {
                return Err(format!("VeriFast cannot check the trait bounds of `{ty}`: too many levels of types"));
            }
            match *ty.kind() {
                ty::Adt(def, args) => {
                    for clause in tcx.clauses_of(def.did()).instantiate(tcx, args).clauses {
                        self.check_clause(clause.skip_norm_wip(), depth + 1)?;
                    }
                    // Dropping a value also drops its fields.
                    if def.did().is_local() {
                        for field in def.all_fields() {
                            let field_ty = tcx.type_of(field.did).instantiate(tcx, args).skip_norm_wip();
                            self.check_ty(self.erase(field_ty), depth + 1)?;
                        }
                    }
                }
                ty::FnDef(def_id, args) => {
                    let args = args.no_bound_vars().unwrap_or_else(|| tcx.instantiate_bound_regions_with_erased(args));
                    self.check_fn(def_id, args, depth)?
                }
                ty::Alias(..) => {
                    self.check_aliases(ty.into(), depth + 1)?;
                    self.check_ty(self.normalize(ty)?, depth + 1)?
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn check_fn(&mut self, def_id: DefId, args: GenericArgsRef<'tcx>, depth: usize) -> Result<(), String> {
        let tcx = self.tcx;
        let trait_did = tcx.trait_of_assoc(def_id);
        if let Some(trait_did) = trait_did {
            // VeriFast has separate specs for these fns, without projections (see translate_fn_name in the translator).
            let is_deref = [tcx.lang_items().deref_trait(), tcx.lang_items().deref_mut_trait()].contains(&Some(trait_did));
            if is_deref && matches!(args.type_at(0).kind(), ty::Adt(def, _) if def.is_manually_drop()) {
                return Ok(());
            }
        }
        let is_checked_call = self.checked_calls.contains(&(def_id, self.erase(args)));
        // The callee's own where-clauses, erased and normalized where possible: an impl fn's where-clause that is one of them is checked too.
        let mut own_clauses: Vec<ty::Clause<'tcx>> = Vec::new();
        for clause in tcx.clauses_of(def_id).instantiate(tcx, args).clauses {
            let erased = self.erase(clause.skip_norm_wip());
            own_clauses.push(self.normalize(erased).unwrap_or(erased));
        }
        for clause in tcx.clauses_of(def_id).instantiate(tcx, args).clauses {
            // The callee's own where-clauses, at a call: callee_bounds.rs checks these at the call, with the ties of closure outputs.
            self.direct = is_checked_call;
            let result = self.check_clause(clause.skip_norm_wip(), depth + 1);
            self.direct = false;
            result?;
        }
        // A call of a trait's fn can be verified with the spec of the impl's fn, which can have its own where-clauses.
        if trait_did.is_some() {
            let args = self.normalize(args)?;
            if let Ok(Some(instance)) = ty::Instance::try_resolve(tcx, self.typing_env, def_id, args) {
                if let ty::InstanceKind::Item(impl_fn) = instance.def {
                    if impl_fn != def_id && !tcx.is_closure_like(impl_fn) {
                        for clause in tcx.clauses_of(impl_fn).instantiate(tcx, instance.args).clauses {
                            // The same bound as one of the trait fn's, which the call checks (rustc requires the impl fn's where-clauses to
                            // follow from the trait fn's and the impl's).
                            let erased = self.erase(clause.skip_norm_wip());
                            self.direct = is_checked_call && own_clauses.contains(&self.normalize(erased).unwrap_or(erased));
                            let result = self.check_clause(clause.skip_norm_wip(), depth + 1);
                            self.direct = false;
                            result?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn normalize<T: TypeFoldable<TyCtxt<'tcx>> + std::fmt::Debug + Clone>(&self, value: T) -> Result<T, String> {
        self.tcx
            .try_normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(value.clone()))
            .map_err(|_| format!("VeriFast cannot check the trait bounds that are relied on here: cannot normalize {value:?}"))
    }

    /// Checks the projections in `arg`.
    fn check_aliases(&mut self, arg: GenericArg<'tcx>, depth: usize) -> Result<(), String> {
        for arg in arg.walk() {
            if let Some(ty) = arg.as_type() {
                if let ty::Alias(_, alias) = *self.erase(ty).kind() {
                    if let ty::AliasTyKind::Projection { def_id } = alias.kind {
                        self.check_projection(def_id, alias.args, depth)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// `args`: the trait's args, then the associated type's own
    fn check_projection(&mut self, item: DefId, args: GenericArgsRef<'tcx>, depth: usize) -> Result<(), String> {
        let trait_did = self.tcx.parent(item);
        let trait_args = args.iter().take(self.tcx.generics_of(trait_did).count()).collect::<Vec<_>>();
        self.check_trait_ref(ty::TraitRef::new_from_args(self.tcx, trait_did, self.tcx.mk_args(&trait_args)), depth)
    }

    fn check_clause(&mut self, clause: ty::Clause<'tcx>, depth: usize) -> Result<(), String> {
        // `direct` is about this clause's own trait reference, not about the projections in its arguments (see check_trait_ref).
        let direct = std::mem::replace(&mut self.direct, false);
        match self.erase(self.tcx.instantiate_bound_regions_with_erased(clause.kind())) {
            ty::ClauseKind::Trait(clause) => {
                if clause.polarity == ty::ClausePolarity::Positive {
                    self.direct = direct;
                    self.check_trait_ref(clause.trait_ref, depth)?;
                }
            }
            ty::ClauseKind::Projection(clause) => {
                let term = clause.projection_term;
                for arg in term.args {
                    self.check_aliases(arg, depth)?;
                }
                self.direct = direct;
                self.check_projection(term.expect_projection_def_id(), term.args, depth)?;
                if let Some(ty) = clause.term.as_type() {
                    self.check_aliases(ty.into(), depth)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Whether nothing can be learnt from an impl of the trait
    fn is_marker(&self, trait_did: DefId) -> bool {
        let items = self.tcx.lang_items();
        self.tcx.trait_is_auto(trait_did)
            || [
                items.sized_trait(),
                items.meta_sized_trait(),
                items.pointee_sized_trait(),
                items.destruct_trait(),
                items.tuple_trait(),
            ]
            .contains(&Some(trait_did))
    }

    /// Checks the bound `trait_ref`, which rustc has found to hold.
    fn check_trait_ref(&mut self, trait_ref: ty::TraitRef<'tcx>, depth: usize) -> Result<(), String> {
        let tcx = self.tcx;
        let trait_did = trait_ref.def_id;
        // Before anything else, as this may check other bounds.
        let direct = std::mem::replace(&mut self.direct, false);
        if self.is_marker(trait_did) {
            return Ok(());
        }
        // A closure whose output's lifetimes are tied to its inputs' (closure_ties.rs): only a called fn's own where-clause may rely on its
        // Fn* bound, since only there callee_bounds.rs makes the output's lifetimes those of the inputs. Checked before `seen_trait_refs`, so
        // that a bound accepted at a call is refused where something else relies on it.
        let tied_closure = tcx.is_fn_trait(trait_did)
            && matches!(trait_ref.self_ty().kind(), ty::Closure(def_id, args) if self.closure_output_is_tied(*def_id, *args));
        if tied_closure && !direct {
            return Err(format!(
                "The trait bound `{}: {}` is relied on here, not only by a where-clause of a called fn. VeriFast tells the output of this \
                 closure apart only through the lifetimes of its arguments and captures, and checks that only at a call whose callee has the \
                 bound as its own where-clause",
                trait_ref.self_ty(),
                trait_ref.print_only_trait_path()
            ));
        }
        for arg in trait_ref.args {
            self.check_aliases(arg, depth)?;
        }
        let trait_ref = self.normalize(trait_ref)?;
        if !self.seen_trait_refs.insert(trait_ref) {
            return Ok(());
        }
        let bound = || format!("`{}: {}`", trait_ref.self_ty(), trait_ref.print_only_trait_path());
        if depth > MAX_DEPTH {
            return Err(format!("VeriFast cannot check the trait bound {}: too many levels of trait bounds", bound()));
        }
        let not_told_apart = || {
            Err(format!(
                "The trait bound {} is relied on here. But VeriFast might not tell the type `{}` apart from another type, for which \
                 the associated types of the trait are different",
                bound(),
                trait_ref.self_ty()
            ))
        };
        let assoc_tys: Vec<DefId> = tcx
            .associated_items(trait_did)
            .in_definition_order()
            .filter(|item| item.is_type())
            .map(|item| item.def_id)
            .collect();
        // VeriFast's projection types do not include the trait's const args.
        if !assoc_tys.is_empty() && trait_ref.args.consts().next().is_some() {
            return Err(format!(
                "The trait bound {} is relied on here. But VeriFast does not tell the associated types of a trait apart for different \
                 const arguments of the trait",
                bound()
            ));
        }
        let Ok(source) = tcx.codegen_select_candidate(self.typing_env.as_query_input(trait_ref)) else {
            return Err(format!("VeriFast cannot check the trait bound {}: cannot find the impl that is used", bound()));
        };
        if !assoc_tys.is_empty() && (self.env_has_lookalike(trait_ref) || !self.env_agrees_on_assoc_tys(trait_ref)) {
            return not_told_apart();
        }
        match source {
            // It follows from the where-clauses.
            ImplSource::Param(_) => return Ok(()),
            ImplSource::Builtin(..) => {
                if let ty::Tuple(_) | ty::Array(..) = trait_ref.self_ty().kind() {
                    // E.g. `(T, U): Clone`
                    if assoc_tys.is_empty() && trait_ref.args.len() == 1 {
                        for elem in trait_ref.self_ty().walk().skip(1).filter_map(|arg| arg.as_type()) {
                            if tcx.codegen_select_candidate(
                                self.typing_env.as_query_input(ty::TraitRef::new(tcx, trait_did, [elem]))
                            ).is_ok() {
                                self.check_trait_ref(ty::TraitRef::new(tcx, trait_did, [elem]), depth + 1)?;
                            }
                        }
                    }
                }
                if tcx.is_fn_trait(trait_did) {
                    match trait_ref.self_ty().kind() {
                        ty::Closure(def_id, args) if self.closure_determines_output(*def_id, args) => {}
                        // VeriFast's type of a fn item is its path, without the generic arguments.
                        ty::FnDef(_, args) if args.skip_binder().is_empty() => {}
                        _ => return not_told_apart(),
                    }
                } else if !assoc_tys.is_empty()
                    && tcx.lang_items().pointee_trait() != Some(trait_did)
                    && trait_ref.fold_with(&mut Unwrapper(tcx)) != trait_ref
                {
                    return not_told_apart();
                }
            }
            ImplSource::UserDefined(data) => {
                if !assoc_tys.is_empty() && !self.has_the_meaning(trait_ref, data.impl_def_id) {
                    return not_told_apart();
                }
                for clause in tcx.clauses_of(data.impl_def_id).instantiate(tcx, data.args).clauses {
                    self.check_clause(clause.skip_norm_wip(), depth + 1)?;
                }
                // The impl's associated types can be projections, or mention them, or have bounds themselves.
                let implementors = tcx.impl_item_implementor_ids(data.impl_def_id);
                for item in &assoc_tys {
                    let (value, parent_args) = match implementors.get(item) {
                        Some(impl_item) => (*impl_item, data.args),
                        None if tcx.defaultness(*item).has_value() => (*item, trait_ref.args),
                        None => return not_told_apart(),
                    };
                    let value_args = self.with_own_args(value, parent_args);
                    let value_ty = self.erase(tcx.type_of(value).instantiate(tcx, value_args).skip_norm_wip());
                    self.check_ty(value_ty, depth + 1)?;
                }
            }
        }
        // What the bound implies
        for clause in tcx.explicit_super_clauses_of(trait_did).iter_instantiated_copied(tcx, trait_ref.args) {
            let (clause, _) = clause.skip_norm_wip();
            // `C: FnMut<A>` implies `C: FnOnce<A>`, with the same output, checked at the same call.
            self.direct = tied_closure && direct;
            let result = self.check_clause(clause, depth + 1);
            self.direct = false;
            result?;
        }
        for item in &assoc_tys {
            let args = self.with_own_args(*item, trait_ref.args);
            for clause in tcx.explicit_item_bounds(*item).iter_instantiated_copied(tcx, args) {
                let (clause, _) = clause.skip_norm_wip();
                self.check_clause(clause, depth + 1)?;
            }
        }
        Ok(())
    }

    /// Whether VeriFast's type of a closure determines its output type. VeriFast numbers the closures by their paths. These are unique
    /// for the closures in the fns of this crate (see unique_path), but do not include the generic arguments of the fn. VeriFast's type of
    /// the closure has the type and const args of the fn and of the impl that it is in (G257, and std_capturing_closure_N_ since
    /// 2026-12-23), but not their lifetime args. So the output type must not mention lifetimes, other than those of the closure's own
    /// arguments. This also goes for a fn without lifetime params: the lifetimes of its local variables are not
    /// determined by the closure's path either (G357).
    fn closure_determines_output(&self, def_id: DefId, args: GenericArgsRef<'tcx>) -> bool {
        let tcx = self.tcx;
        let root = tcx.typeck_root_def_id(def_id);
        if !def_id.is_local() || !matches!(tcx.def_kind(root), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let closure = args.as_closure();
        // The type and const args of the items around the closure are part of VeriFast's type of it, for a verified closure
        // (std_capturing_closure_N_) as for one that is not (std_opaque_closure_, G257). Its lifetime args are not (G200): so the
        // output must not mention them, nor a region of the body around it. Since 2026-12-23 it may if each of its regions is tied to one
        // of the closure's arguments or captures (closure_ties.rs): then VeriFast's output is the output with those lifetimes, which are
        // in VeriFast's generic arguments of the trait and in its type of the closure, and the body is verified for it. Only where a
        // call checks it (see `direct` in check_trait_ref).
        !self.erase(closure.sig()).output().skip_binder().has_erased_regions() || self.closure_output_is_tied(def_id, args)
    }

    /// Whether the closure's output has regions, each tied to one of its arguments or captures (closure_ties.rs)
    fn closure_output_is_tied(&self, def_id: DefId, args: GenericArgsRef<'tcx>) -> bool {
        let closure = args.as_closure();
        self.erase(closure.sig()).output().skip_binder().has_erased_regions() && crate::closure_ties::ties(def_id).is_some()
    }

    /// Whether the body has a where-clause for another trait reference that VeriFast does not tell apart from `trait_ref`, as in
    /// `where *const T: Tr, *mut T: Tr`.
    fn env_has_lookalike(&self, trait_ref: ty::TraitRef<'tcx>) -> bool {
        let tcx = self.tcx;
        self.typing_env.param_env.caller_bounds().filter_map(|clause| clause.as_trait_clause()).any(|clause| {
            let bound = self.erase(tcx.instantiate_bound_regions_with_erased(clause).trait_ref);
            bound.def_id == trait_ref.def_id
                && bound != trait_ref
                && bound.fold_with(&mut Merger(tcx)) == trait_ref.fold_with(&mut Merger(tcx))
        })
    }

    /// Whether the body's where-clauses for `trait_ref`, which can be for different lifetimes, give each associated type only one
    /// value, up to lifetimes. So a where-clause for `'static` does not stand in for another lifetime with other associated types.
    fn env_agrees_on_assoc_tys(&self, trait_ref: ty::TraitRef<'tcx>) -> bool {
        let tcx = self.tcx;
        let mut values: Vec<(DefId, ty::Term<'tcx>)> = Vec::new();
        for clause in self.typing_env.param_env.caller_bounds() {
            let kind = self.erase(tcx.instantiate_bound_regions_with_erased(clause.kind()));
            if let ty::ClauseKind::Projection(clause) = kind {
                if clause.projection_term.trait_ref(tcx) == trait_ref {
                    let item: DefId = clause.projection_term.expect_projection_def_id();
                    if values.iter().any(|(other_item, value)| *other_item == item && *value != clause.term) {
                        return false;
                    }
                    values.push((item, clause.term));
                }
            }
        }
        true
    }

    /// `parent_args`, followed by args for the own params of the associated type `item`: erased lifetimes. (VeriFast does not support
    /// associated types with other params; they stand for themselves.)
    fn with_own_args(&self, item: DefId, parent_args: GenericArgsRef<'tcx>) -> GenericArgsRef<'tcx> {
        ty::GenericArgs::for_item(self.tcx, item, |param, _| match parent_args.get(param.index as usize) {
            Some(arg) => *arg,
            None => match param.kind {
                ty::GenericParamDefKind::Lifetime => self.tcx.lifetimes.re_erased.into(),
                _ => self.tcx.mk_param_from_def(param),
            },
        })
    }

    /// Whether `impl_did`, the impl that rustc uses for `trait_ref`, gives VeriFast's projections on `trait_ref` their meaning (see
    /// above).
    fn has_the_meaning(&self, trait_ref: ty::TraitRef<'tcx>, impl_did: DefId) -> bool {
        let tcx = self.tcx;
        // One impl for several fn pointer types, with associated types that can depend on the part that VeriFast drops
        let header = tcx.impl_trait_ref(impl_did).skip_binder();
        let has_generic_fn_ptr = header
            .args
            .iter()
            .flat_map(|arg| arg.walk())
            .filter_map(|arg| arg.as_type())
            .any(|ty| ty.is_fn_ptr() && ty.has_non_region_param());
        if has_generic_fn_ptr {
            return false;
        }
        let unwrapped = trait_ref.fold_with(&mut Unwrapper(tcx));
        let mut with_wrappers = false;
        if unwrapped != trait_ref {
            match tcx.codegen_select_candidate(self.typing_env.as_query_input(unwrapped)) {
                Ok(ImplSource::UserDefined(data)) if data.impl_def_id == impl_did => {}
                Ok(_) => return false,
                // The type without the wrappers does not implement the trait (or that is not known).
                Err(_) => with_wrappers = true,
            }
        }
        let trait_ref = if with_wrappers { trait_ref } else { unwrapped };
        !tcx.all_impls(trait_ref.def_id).any(|other| {
            other != impl_did
                && tcx.impl_polarity(other) != ty::ImplPolarity::Negative
                && args_may_coincide(trait_ref.args, tcx.impl_trait_ref(other).skip_binder().args)
                && self.might_apply_to_lookalike(trait_ref, other, with_wrappers)
        })
    }

    fn may_hold(infcx: &InferCtxt<'tcx>, clause: ty::Clause<'tcx>) -> bool {
        infcx.predicate_may_hold(&Obligation::new(
            infcx.tcx,
            ObligationCause::dummy(),
            ty::ParamEnv::empty(),
            clause.as_predicate(),
        ))
    }

    /// Whether the impl `other` might apply to a trait reference that VeriFast might not tell apart from an instance of `trait_ref`.
    /// Anything that cannot be decided counts as "might apply". `with_wrappers`: whether those with more `UnsafeCell`s and
    /// `ManuallyDrop`s count.
    fn might_apply_to_lookalike(&self, trait_ref: ty::TraitRef<'tcx>, other: DefId, with_wrappers: bool) -> bool {
        let tcx = self.tcx;
        let infcx = tcx.infer_ctxt().build(ty::TypingMode::non_body_analysis());
        let mut generalizer = Generalizer { infcx: &infcx, with_wrappers, params: Vec::new() };
        let mut headers: Vec<Vec<GenericArg<'tcx>>> = vec![Vec::new()];
        for arg in trait_ref.args.fold_with(&mut generalizer) {
            let alternatives: Vec<GenericArg<'tcx>> = match arg.as_type() {
                Some(ty) => match VfMirCapnpBuilder::vf_lookalikes(tcx, &infcx, ty, with_wrappers) {
                    Some(tys) => tys.into_iter().map(|ty| ty.into()).collect(),
                    None => return true,
                },
                None => vec![arg],
            };
            if headers.len() * alternatives.len() > MAX_COUNT {
                return true;
            }
            headers = headers
                .iter()
                .flat_map(|prefix| {
                    alternatives.iter().map(|alternative| prefix.iter().copied().chain([*alternative]).collect::<Vec<_>>())
                })
                .collect();
        }
        let params = generalizer.params;
        headers.iter().any(|header_args| {
            infcx.probe(|_| {
                let header = ty::TraitRef::new_from_args(tcx, trait_ref.def_id, tcx.mk_args(header_args));
                let other_args = infcx.fresh_args_for_item(DUMMY_SP, other);
                let other_header = tcx.impl_trait_ref(other).instantiate(tcx, other_args).skip_norm_wip();
                let Ok(unified) = infcx.at(&ObligationCause::dummy(), ty::ParamEnv::empty()).eq(
                    DefineOpaqueTypes::Yes,
                    header,
                    other_header,
                ) else {
                    return false;
                };
                unified.obligations.iter().all(|o| infcx.predicate_may_hold(o))
                    && tcx
                        .clauses_of(other)
                        .instantiate(tcx, other_args)
                        .clauses
                        .into_iter()
                        .all(|clause| Self::may_hold(&infcx, clause.skip_norm_wip()))
                    && params.iter().all(|(param, var)| self.param_might_look_like(&infcx, *param, *var))
            })
        })
    }

    /// Whether the body's type parameter `param` can stand for a type that VeriFast might not tell apart from `ty`, given the trait
    /// bounds on it in the body's where-clauses.
    fn param_might_look_like(&self, infcx: &InferCtxt<'tcx>, param: Ty<'tcx>, ty: Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        let ty = infcx.deeply_resolve_via_unification_table(ty);
        if ty.is_ty_var() {
            return true;
        }
        let ty = ty.fold_with(&mut Generalizer { infcx, with_wrappers: true, params: Vec::new() });
        let Some(lookalikes) = VfMirCapnpBuilder::vf_lookalikes(tcx, infcx, ty, true) else { return true };
        let bounds: Vec<ty::TraitRef<'tcx>> = self
            .typing_env
            .param_env
            .caller_bounds()
            .filter_map(|clause| clause.as_trait_clause())
            .map(|clause| tcx.instantiate_bound_regions_with_erased(clause))
            .filter(|clause| {
                clause.polarity == ty::ClausePolarity::Positive
                    && clause.self_ty() == param
                    && !self.is_marker(clause.def_id())
            })
            .map(|clause| tcx.erase_and_anonymize_regions(clause.trait_ref))
            .collect();
        lookalikes.into_iter().any(|lookalike| {
            bounds.iter().all(|bound| {
                let mut generalizer = Generalizer { infcx, with_wrappers: true, params: Vec::new() };
                let args: Vec<GenericArg<'tcx>> =
                    [lookalike.into()].into_iter().chain(bound.args.iter().skip(1).map(|arg| arg.fold_with(&mut generalizer))).collect();
                let bound = ty::TraitRef::new_from_args(tcx, bound.def_id, tcx.mk_args(&args));
                infcx.predicate_may_hold(&Obligation::new(tcx, ObligationCause::dummy(), ty::ParamEnv::empty(), bound))
            })
        })
    }
}
