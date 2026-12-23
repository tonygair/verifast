//! Calls of `<S as ExactSizeIterator>::len` that run the trait's provided body, for a struct S of this crate.
//!
//! The provided body is `let (lower, upper) = self.size_hint(); assert_eq!(upper, Some(lower)); lower`. VeriFast does not take that on
//! trust: it reads the body in the MIR of the core library that this rustc uses, which is also what rustc compiles, and follows it from
//! the start under one assumption about the result `r` of the first call: `r.1 == Some(r.0)`. On that path, the body must
//! - first call `<Self as Iterator>::size_hint` with its own argument, and call it only once;
//! - then do nothing but compute with its own locals: no write through a pointer, no other call, and no branch that this
//!   assumption does not decide (the comparison of `assert_eq!`, which rustc has inlined, is followed step by step); and
//! - return `r.0`.
//! Anything else in the body, on that path, and the fn is not recognized (then the call is left as it is).
//!
//! Then the call `len(x)` behaves as `{ let r = size_hint(x); r.0 }` whenever `r.1 == Some(r.0)`. So the translator verifies it as the call
//! `size_hint(x)`, followed by a proof that `r.1 == Some(r.0)` and the assignment of `r.0`. What the body does when the assumption is false
//! (it panics) need not be modelled, because VeriFast proves that this does not happen.
//!
//! SOUNDNESS:
//! - The callee is the provided body itself: rustc resolves the call, with the caller's typing environment, to that body (not to a fn of
//!   S's impl, or of another impl). So a call through a type parameter, which can be any impl, is never replaced.
//! - Only for a struct of this crate. Its impl of Iterator is the one in this crate, so `size_hint` is the fn that VeriFast verifies.
//! - The call of size_hint in the body is `<Self as Iterator>::size_hint` with Self the type parameter; at the call, Self is S, as in the
//!   call of size_hint that replaces it, which gets the same generic args and the same argument.
//! - A call does more with the references that it is given than its body does (see inlined.rs). Here the reference is given to size_hint,
//!   and len does nothing else with any memory while it runs, so nothing can conflict with it.
//! - If size_hint unwinds, len unwinds at once (its call of size_hint has `unwind continue`: no cleanup), as the call that replaces it does.
//! - `self.len()` with `self: &mut S` calls core's `impl ExactSizeIterator for &mut I`, whose len is `(**self).len()`. Its body is read
//!   too (is_mut_ref_forwarding_len): it makes the shared reborrow `&**self` and gives it to len for I, and does nothing else. Then the
//!   call is replaced by size_hint for S, given `&**x` for the call's argument x, which the translator makes as it makes that MIR
//!   statement (with the rules for creating a shared reference).
//! - The certificate is a property of the MIR of the core library of this rustc; a different core is read again in each run.

use rustc_attr_ir::lang_items::LangItem;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{self, BinOp, BorrowKind, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, GenericArgsRef, TyCtxt};
use rustc_span::Span;

/// The call that replaces such a call of len: `size_hint` (with the struct as Self) and, if len was called for `&mut S`
/// (`self.len()` in a fn with `self: &mut S`), the shared reborrow `&**x` of len's argument x that the struct's len is given.
pub struct SizeHintCall<'tcx> {
    pub func: Operand<'tcx>,
    pub reborrowed_arg: Option<Rvalue<'tcx>>,
}

/// If this terminator of `body` is a call of the provided `ExactSizeIterator::len` for a struct S of this crate, or of core's
/// `impl ExactSizeIterator for &mut I`'s len (which is `(**self).len()`) for `&mut S`, the call of `Iterator::size_hint` that replaces it.
pub fn size_hint_call<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, terminator: &TerminatorKind<'tcx>, span: Span) -> Option<SizeHintCall<'tcx>> {
    let TerminatorKind::Call { func, args, target: Some(_), .. } = terminator else { return None };
    let (callee, generic_args) = func.const_fn_def()?;
    if args.len() != 1 || generic_args.len() != 1 || !is_exact_size_iterator_len(tcx, callee) {
        return None;
    }
    let typing_env = body.typing_env(tcx);
    let self_ty = generic_args.type_at(0);
    // `&mut S`: the call runs core's impl for `&mut I`, which calls len for S with `&**self`.
    let (struct_ty, reborrowed_arg) = match self_ty.kind() {
        ty::Ref(_, inner, ty::Mutability::Mut) => {
            let instance = ty::Instance::try_resolve(tcx, typing_env, callee, generic_args).ok().flatten()?;
            let ty::InstanceKind::Item(forwarding) = instance.def else { return None };
            if !is_mut_ref_forwarding_len(tcx, forwarding, callee) {
                return None;
            }
            // len's argument is a local, which the call moves or copies.
            let (Operand::Move(arg) | Operand::Copy(arg)) = &args[0].node else { return None };
            let arg = arg.as_local()?;
            let place = tcx.mk_place_deref(tcx.mk_place_deref(Place::from(arg)));
            (*inner, Some(Rvalue::Ref(tcx.lifetimes.re_erased, BorrowKind::Shared, place)))
        }
        _ => (self_ty, None),
    };
    let ty::Adt(adt, _) = struct_ty.kind() else { return None };
    if !adt.is_struct() || !adt.did().is_local() {
        return None;
    }
    let struct_args = tcx.mk_args(&[struct_ty.into()]);
    // The provided body is the one that runs.
    let instance = ty::Instance::try_resolve(tcx, typing_env, callee, struct_args).ok().flatten()?;
    if !matches!(instance.def, ty::InstanceKind::Item(def_id) if def_id == callee) {
        return None;
    }
    let size_hint = size_hint_fn(tcx, callee)?;
    if !body_is_size_hint_dot_0(tcx, callee, size_hint) {
        return None;
    }
    Some(SizeHintCall { func: Operand::function_handle(tcx, size_hint, struct_args, span), reborrowed_arg })
}

/// Whether `forwarding` is len in core's `impl<I: ExactSizeIterator + ?Sized> ExactSizeIterator for &mut I`, and its body is `len::<I>(&**self)`,
/// with nothing else on the path to its return.
fn is_mut_ref_forwarding_len(tcx: TyCtxt<'_>, forwarding: DefId, len: DefId) -> bool {
    if forwarding.is_local() || tcx.crate_name(forwarding.krate) != rustc_span::sym::core || !tcx.is_mir_available(forwarding) {
        return false;
    }
    let Some(impl_did) = tcx.impl_of_assoc(forwarding) else { return false };
    if tcx.impl_opt_trait_id(impl_did) != tcx.trait_of_assoc(len) {
        return false;
    }
    let impl_self_ty = tcx.type_of(impl_did).instantiate_identity().skip_normalization();
    let ty::Ref(_, inner, ty::Mutability::Mut) = impl_self_ty.kind() else { return false };
    let ty::Param(param) = inner.kind() else { return false };
    let body = tcx.optimized_mir(forwarding);
    if body.arg_count != 1 {
        return false;
    }
    // `_k = &(*(*_1))`, or `_c = copy (*_1); _k = &(*_c)`; then `_0 = len::<I>(_k)`; then return.
    let self_local = Local::from_usize(1);
    let is_deref_of = |place: &Place<'_>, local: Local, derefs: usize| {
        place.local == local && place.projection.len() == derefs && place.projection.iter().all(|elem| matches!(elem, ProjectionElem::Deref))
    };
    let mut copied: Option<Local> = None; // holds `*_1`
    let mut reborrowed: Option<Local> = None; // holds `&**_1`
    let mut block = mir::START_BLOCK;
    for _ in 0..=body.basic_blocks.len() {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
                StatementKind::Assign(assignment) => {
                    let (lhs, rvalue) = &**assignment;
                    let Some(lhs) = lhs.as_local() else { return false };
                    if lhs == mir::RETURN_PLACE || lhs == self_local || reborrowed.is_some() || Some(lhs) == copied {
                        return false;
                    }
                    match rvalue {
                        Rvalue::Use(Operand::Copy(place), ..) if copied.is_none() && is_deref_of(place, self_local, 1) => copied = Some(lhs),
                        Rvalue::Ref(_, BorrowKind::Shared, place)
                            if is_deref_of(place, self_local, 2) || copied.is_some_and(|c| is_deref_of(place, c, 1)) =>
                        {
                            reborrowed = Some(lhs)
                        }
                        _ => return false,
                    }
                }
                _ => return false,
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Goto { target } => block = *target,
            TerminatorKind::Call { func, args, destination, target: Some(target), unwind: mir::UnwindAction::Continue, .. } => {
                let Some((callee, callee_args)) = func.const_fn_def() else { return false };
                let arg_ok = match &args[..] {
                    [arg] => match &arg.node {
                        Operand::Move(place) | Operand::Copy(place) => reborrowed.is_some() && place.as_local() == reborrowed,
                        _ => false,
                    },
                    _ => false,
                };
                let is_len_of_param = callee == len && callee_args.len() == 1 && matches!(callee_args.type_at(0).kind(), ty::Param(p) if p.index == param.index);
                if !arg_ok || !is_len_of_param || destination.as_local() != Some(mir::RETURN_PLACE) {
                    return false;
                }
                // Then straight to the return.
                let next = &body.basic_blocks[*target];
                return next.statements.iter().all(|s| matches!(s.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop))
                    && matches!(next.terminator().kind, TerminatorKind::Return);
            }
            _ => return false,
        }
    }
    false
}

/// Whether the fn is `len` of core's `ExactSizeIterator`, the trait fn itself (it has the provided body)
fn is_exact_size_iterator_len(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if def_id.is_local() || tcx.crate_name(def_id.krate) != rustc_span::sym::core {
        return false;
    }
    if tcx.opt_item_name(def_id).map_or(true, |name| name.as_str() != "len") {
        return false;
    }
    let Some(trait_did) = tcx.trait_of_assoc(def_id) else { return false };
    // Its own path in core (it is printed as `std::iter::..` or `core::iter::..`, depending on the crate).
    tcx.def_path(trait_did).to_string_no_crate_verbose() == "::iter::traits::exact_size::ExactSizeIterator"
        && tcx.defaultness(def_id).has_value()
}

/// `size_hint` of core's `Iterator`, which must be the only supertrait of the trait of `len`
fn size_hint_fn(tcx: TyCtxt<'_>, len: DefId) -> Option<DefId> {
    let iterator = tcx.get_diagnostic_item(rustc_span::sym::Iterator)?;
    let trait_did = tcx.trait_of_assoc(len)?;
    let supertraits: Vec<DefId> = tcx.explicit_super_clauses_of(trait_did)
        .iter_identity_copied()
        .filter_map(|clause| clause.skip_norm_wip().0.as_trait_clause().map(|t| t.def_id()))
        .collect();
    // Besides Iterator, only the marker of `Self: ?Sized` that rustc adds.
    let is_sizedness = |did: DefId| [LangItem::Sized, LangItem::MetaSized, LangItem::PointeeSized].iter().any(|&item| tcx.is_lang_item(did, item));
    if !supertraits.contains(&iterator) || !supertraits.iter().all(|&did| did == iterator || is_sizedness(did)) {
        return None;
    }
    tcx.associated_item_def_ids(iterator).iter().copied().find(|&did| tcx.opt_item_name(did).is_some_and(|n| n.as_str() == "size_hint"))
}

/// What a local holds on the path that is followed
#[derive(Clone, Copy, PartialEq, Debug)]
enum Val {
    Unknown,
    SelfArg,
    Hint,      // the result r of size_hint
    Lower,     // r.0
    SomeLower, // r.1, and any other value Some(r.0)
    Ref(Local),
    Bool(bool),
    Discr(u128),
    RefPair(Local, Local), // (&a, &b), as `assert_eq!` makes it
}

fn is_identity_args<'tcx>(args: GenericArgsRef<'tcx>) -> bool {
    args.len() == 1 && matches!(args.type_at(0).kind(), ty::Param(p) if p.index == 0)
}

/// Whether the provided body of `len` is `size_hint(self).0` whenever the result r of size_hint has `r.1 == Some(r.0)`
fn body_is_size_hint_dot_0<'tcx>(tcx: TyCtxt<'tcx>, len: DefId, size_hint: DefId) -> bool {
    if !tcx.is_mir_available(len) {
        return false;
    }
    follow(tcx, tcx.optimized_mir(len), size_hint).unwrap_or(false)
}

fn follow<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, size_hint: DefId) -> Option<bool> {
    if body.arg_count != 1 {
        return None;
    }
    let mut vals = vec![Val::Unknown; body.local_decls.len()];
    vals[1] = Val::SelfArg;
    let mut called_size_hint = false;
    let mut block = mir::START_BLOCK;
    // The path has no loops: it is at most as long as the number of blocks.
    for _ in 0..=body.basic_blocks.len() {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
                StatementKind::Assign(assignment) => {
                    let (lhs, rvalue) = &**assignment;
                    let lhs = lhs.as_local()?;
                    // The body must first call size_hint.
                    if !called_size_hint {
                        return None;
                    }
                    let val = eval_rvalue(tcx, body, &vals, rvalue)?;
                    vals[lhs.as_usize()] = val;
                }
                _ => return None,
            }
        }
        match &data.terminator().kind {
            TerminatorKind::Goto { target } => block = *target,
            TerminatorKind::Return => return Some(called_size_hint && vals[0] == Val::Lower),
            TerminatorKind::SwitchInt { discr, targets } => {
                let value = match eval_operand(body, &vals, discr)? {
                    Val::Bool(b) => b as u128,
                    Val::Discr(d) => d,
                    _ => return None,
                };
                block = targets.target_for_value(value);
            }
            TerminatorKind::Call { func, args, destination, target: Some(target), unwind, .. } => {
                // If it unwinds, len unwinds straight away, as the call that replaces it does: there is no cleanup in len.
                if !matches!(unwind, mir::UnwindAction::Continue) {
                    return None;
                }
                let (callee, callee_args) = func.const_fn_def()?;
                let destination = destination.as_local()?;
                if callee == size_hint {
                    // Only once, first, with the fn's own argument.
                    if called_size_hint || !is_identity_args(callee_args) || args.len() != 1 {
                        return None;
                    }
                    if eval_operand(body, &vals, &args[0].node)? != Val::SelfArg {
                        return None;
                    }
                    called_size_hint = true;
                    vals[destination.as_usize()] = Val::Hint;
                } else {
                    // No other call: what it does would be taken on trust. (In this core, `Option<usize>`'s eq is inlined.)
                    return None;
                }
                block = *target;
            }
            _ => return None,
        }
    }
    None
}

fn eval_operand<'tcx>(body: &mir::Body<'tcx>, vals: &[Val], operand: &Operand<'tcx>) -> Option<Val> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => eval_place(body, vals, place),
        Operand::Constant(_) => Some(Val::Unknown),
        _ => None,
    }
}

fn eval_place<'tcx>(_body: &mir::Body<'tcx>, vals: &[Val], place: &Place<'tcx>) -> Option<Val> {
    let mut val = vals[place.local.as_usize()];
    let mut downcast_some = false;
    for elem in place.projection.iter() {
        val = match (elem, val) {
            (ProjectionElem::Deref, Val::Ref(l)) => vals[l.as_usize()],
            (ProjectionElem::Field(f, _), Val::Hint) if f.as_usize() == 0 => Val::Lower,
            (ProjectionElem::Field(f, _), Val::Hint) if f.as_usize() == 1 => Val::SomeLower,
            (ProjectionElem::Downcast(_, variant), Val::SomeLower) if variant.as_usize() == 1 => {
                downcast_some = true;
                Val::SomeLower
            }
            (ProjectionElem::Field(f, _), Val::SomeLower) if downcast_some && f.as_usize() == 0 => {
                downcast_some = false;
                Val::Lower
            }
            // Reading something else is harmless: the value is not known.
            (ProjectionElem::Deref, _) => return Some(Val::Unknown),
            (ProjectionElem::Field(f, _), Val::RefPair(a, _)) if f.as_usize() == 0 => Val::Ref(a),
            (ProjectionElem::Field(f, _), Val::RefPair(_, b)) if f.as_usize() == 1 => Val::Ref(b),
            (_, Val::Unknown) => Val::Unknown,
            _ => return None,
        };
    }
    if downcast_some {
        return None;
    }
    Some(val)
}

fn eval_rvalue<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, vals: &[Val], rvalue: &Rvalue<'tcx>) -> Option<Val> {
    match rvalue {
        Rvalue::Use(operand, ..) => eval_operand(body, vals, operand),
        Rvalue::CopyForDeref(place) => eval_place(body, vals, place),
        Rvalue::Ref(_, BorrowKind::Shared, place) => Some(place.as_local().map_or(Val::Unknown, Val::Ref)),
        Rvalue::Discriminant(place) => match eval_place(body, vals, place)? {
            // Option's variants have their index as discriminant: None 0, Some 1.
            Val::SomeLower => Some(Val::Discr(1)),
            _ => Some(Val::Unknown),
        },
        Rvalue::BinaryOp(BinOp::Eq, operands) => {
            let (a, b) = &**operands;
            match (eval_operand(body, vals, a)?, eval_operand(body, vals, b)?) {
                (Val::Lower, Val::Lower) => Some(Val::Bool(true)),
                _ => Some(Val::Unknown),
            }
        }
        Rvalue::Aggregate(kind, operands) => match &**kind {
            mir::AggregateKind::Adt(did, variant, _, _, _) if tcx.is_lang_item(*did, LangItem::Option) && variant.as_usize() == 1 => {
                match operands.iter().map(|op| eval_operand(body, vals, op)).collect::<Option<Vec<_>>>()?.as_slice() {
                    [Val::Lower] => Some(Val::SomeLower),
                    _ => Some(Val::Unknown),
                }
            }
            mir::AggregateKind::Tuple if operands.len() == 2 => {
                match operands.iter().map(|op| eval_operand(body, vals, op)).collect::<Option<Vec<_>>>()?.as_slice() {
                    [Val::Ref(a), Val::Ref(b)] => Some(Val::RefPair(*a, *b)),
                    _ => Some(Val::Unknown),
                }
            }
            _ => {
                for op in operands.iter() {
                    eval_operand(body, vals, op)?;
                }
                Some(Val::Unknown)
            }
        },
        _ => None,
    }
}
