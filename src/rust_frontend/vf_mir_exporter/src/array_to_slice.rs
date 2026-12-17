//! Calls of `<[T; N]>::as_mut_slice` that can be replaced by the coercion of a `&mut [T; N]` to a `&mut [T]`, for the refinement checker.
//!
//! What the fn does is not taken on trust: it is read from the fn's MIR in the core library that this rustc uses, which is also what rustc compiles.
//!
//! A call does more with a reference that it is given than a coercion does: the reference must be valid when the call starts, and nothing may
//! conflict with it until the call returns (see inlined.rs). Also, what may be done with the memory after the call can differ. In Tree Borrows, a
//! new `&mut` to an UnsafeCell still allows writes through older pointers, but one that was given to a call does not.
//!
//! SOUNDNESS: nothing is lost if another call does the same right after it. So a call is only replaced if
//! - the fn does nothing but the coercion;
//! - the statement right before the call makes the reference, and the call is all that it is used for;
//! - the result, or a reborrow of it, is given to `<[T]>::get_unchecked_mut`, and that is all that it is used for; and
//! - between the two calls, only locals are accessed whose address is not taken. So nothing accesses the array there.
//!
//! Then all that gets access to the array through this reference gets it from the reference that get_unchecked_mut is given, which is to the same
//! memory. It has to be that particular fn, because not each call treats its arguments so. E.g. a call of the intrinsic `transmute` does not.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{self, BorrowKind, CastKind, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Ty, TyCtxt};

/// Whether this terminator of `body` is such a call
pub fn is_replaceable_by_coercion<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, terminator: &TerminatorKind<'tcx>) -> bool {
    let TerminatorKind::Call { func, args, destination, target: Some(target), .. } = terminator else { return false };
    let Some((callee, _)) = func.const_fn_def() else { return false };
    let [arg] = &args[..] else { return false };
    let Operand::Move(arg) = &arg.node else { return false };
    let Some(reference) = arg.as_local() else { return false };
    let Some(slice) = destination.as_local() else { return false };
    if !is_method_in_core(tcx, callee, "as_mut_slice", |ty| matches!(ty.kind(), ty::Array(elem, _) if matches!(elem.kind(), ty::Param(_))))
        || !only_coerces_its_argument(tcx, callee)
    {
        return false;
    }
    let Some(block) = body.basic_blocks.iter().find(|block| std::ptr::eq(&block.terminator().kind, terminator)) else { return false };
    let Some(StatementKind::Assign(assignment)) = block.statements.last().map(|statement| &statement.kind) else { return false };
    let (place, Rvalue::Ref(_, BorrowKind::Mut { .. }, borrowed)) = &**assignment else { return false };
    // It is moved to the call, so it is not used after it.
    place.as_local() == Some(reference) && borrowed.local != reference && goes_straight_to_get_unchecked_mut(tcx, body, slice, &body.basic_blocks[*target])
}

/// Whether all that happens to the value that `slice` has at the start of `block` is that the call at the end of it gives it to get_unchecked_mut
fn goes_straight_to_get_unchecked_mut<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, mut slice: Local, block: &mir::BasicBlockData<'tcx>) -> bool {
    let mut uses = Uses { counts: vec![0; body.local_decls.len()], address_taken: vec![false; body.local_decls.len()] };
    uses.visit_body(body);
    // Where it gets the slice, and where it passes it on
    let is_used_once = |local: Local| uses.counts[local.as_usize()] == 2;
    let is_private = |local: Local| !uses.address_taken[local.as_usize()];
    let is_harmless = |operand: &Operand<'tcx>| match operand {
        Operand::Copy(place) | Operand::Move(place) => place.as_local().is_some_and(is_private),
        Operand::Constant(_) => true,
        _ => false,
    };
    if !is_used_once(slice) || !is_private(slice) {
        return false;
    }
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::Nop => {}
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) if is_private(*local) => {}
            StatementKind::Assign(assignment) => {
                let (to, value) = &**assignment;
                let Some(to) = to.as_local() else { return false };
                if !is_private(to) {
                    return false;
                }
                match value {
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, place) if is_deref_of(*place, slice) && is_used_once(to) => slice = to,
                    Rvalue::Use(Operand::Move(from), ..) if from.as_local() == Some(slice) && is_used_once(to) => slice = to,
                    Rvalue::Use(operand, ..) if is_harmless(operand) => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    let TerminatorKind::Call { func, args, .. } = &block.terminator().kind else { return false };
    let Some((callee, _)) = func.const_fn_def() else { return false };
    let [this, index] = &args[..] else { return false };
    matches!(&this.node, Operand::Move(place) if place.as_local() == Some(slice))
        && is_harmless(&index.node)
        && is_method_in_core(tcx, callee, "get_unchecked_mut", |ty| matches!(ty.kind(), ty::Slice(elem) if matches!(elem.kind(), ty::Param(_))))
}

fn is_deref_of(place: Place<'_>, local: Local) -> bool {
    place.local == local && matches!(place.projection[..], [ProjectionElem::Deref])
}

/// For each local, how often it occurs, apart from the start and the end of its storage, and whether its address is taken
struct Uses {
    counts: Vec<usize>,
    address_taken: Vec<bool>,
}

impl<'tcx> Visitor<'tcx> for Uses {
    fn visit_local(&mut self, local: Local, context: PlaceContext, _: mir::Location) {
        if context.is_use() {
            self.counts[local.as_usize()] += 1;
        }
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: mir::Location) {
        if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = rvalue {
            if !matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
                self.address_taken[place.local.as_usize()] = true;
            }
        }
        self.super_rvalue(rvalue, location);
    }
}

/// Whether this is the fn of that name in an inherent impl in core, for such a type
fn is_method_in_core<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, name: &str, is_self_ty: impl Fn(Ty<'tcx>) -> bool) -> bool {
    tcx.crate_name(def_id.krate) == rustc_span::sym::core
        && !def_id.is_local()
        && tcx.opt_item_name(def_id).is_some_and(|item_name| item_name.as_str() == name)
        && tcx.inherent_impl_of_assoc(def_id).is_some_and(|impl_| is_self_ty(tcx.type_of(impl_).instantiate_identity().skip_normalization()))
}

/// Whether all that the fn does is `return x as &mut [T]`, for its parameter `x: &mut [T; N]`
fn only_coerces_its_argument(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    if !tcx.is_mir_available(def_id) {
        return false;
    }
    let body = tcx.optimized_mir(def_id);
    let [block] = &body.basic_blocks.raw[..] else { return false };
    let [statement] = &block.statements[..] else { return false };
    let StatementKind::Assign(assignment) = &statement.kind else { return false };
    let (result, Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), Operand::Copy(arg) | Operand::Move(arg), to)) = &**assignment else {
        return false;
    };
    let from = body.local_decls[mir::Local::from_usize(1)].ty;
    let same_elems = match (from.kind(), to.kind()) {
        (ty::Ref(_, from, ty::Mutability::Mut), ty::Ref(_, to, ty::Mutability::Mut)) => {
            matches!((from.kind(), to.kind()), (ty::Array(from, _), ty::Slice(to)) if from == to)
        }
        _ => false,
    };
    body.arg_count == 1
        && same_elems
        && result.as_local() == Some(mir::RETURN_PLACE)
        && arg.as_local() == Some(mir::Local::from_usize(1))
        && matches!(block.terminator().kind, TerminatorKind::Return)
}
