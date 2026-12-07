//! Two-phase borrows that do the same as ordinary `&mut` borrows, for the refinement checker (G404).
//!
//! In Stacked Borrows, an ordinary `&mut` is a write: older pointers to the place can no longer be used, and the new reference cannot be used once the
//! place is accessed in another way. The two-phase borrow of the receiver of a method call does neither. So a program with a two-phase borrow can be
//! free of undefined behavior where the same program with an ordinary one is not. That is so even if nothing is between the borrow and the call: a raw
//! pointer made from `y` before `y.f()` can still be used after it, but not after `f(&mut *y)` with an ordinary borrow.
//!
//! SOUNDNESS: `t = &mut *y`, two-phase, does the same as an ordinary one if
//! - y is a reference that nothing else is made from: it is a parameter, or made in the same block by an ordinary `&mut`, and this is all that it is
//!   used for. It may be moved or unsized first, in the same block. So no other pointer made from it lives on because the borrow is not a write;
//! - all that t is used for is that it is moved to a call of a Rust fn, which makes its own reference from it. An intrinsic or a foreign fn could keep t
//!   itself; and
//! - until that call, y stays valid, so that the call could as well have been given y. That is so if
//!   - y is a parameter: an access that conflicts with it is undefined behavior until the fn returns; or
//!   - y is a borrow of a local, or of a part of it: to make y was a write, so older pointers cannot access the place, and the borrow checker sees the
//!     accesses to the local itself; or
//!   - all that happens is that integers are computed from places that y cannot point to.
//!
//! If the place has a type that is not Unpin, an ordinary `&mut` is no write either, and there is no difference at all.

use rustc_middle::mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{self, BasicBlock, BorrowKind, CastKind, Local, MutBorrowKind, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Ty, TyCtxt};

pub fn is_two_phase(kind: &BorrowKind) -> bool {
    matches!(kind, BorrowKind::Mut { kind: MutBorrowKind::TwoPhaseBorrow })
}

/// Whether this rvalue of `body`, a two-phase borrow, does the same as an ordinary one
pub fn is_same_as_ordinary<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, rvalue: &Rvalue<'tcx>) -> bool {
    let Rvalue::Ref(_, _, borrowed) = rvalue else { return false };
    if !matches!(borrowed.projection[..], [ProjectionElem::Deref]) || !is_mut_ref(body.local_decls[borrowed.local].ty) {
        return false;
    }
    let y = borrowed.local;
    let Some((block, index, t)) = body.basic_blocks.iter_enumerated().find_map(|(block, data)| {
        data.statements.iter().enumerate().find_map(|(index, statement)| match &statement.kind {
            StatementKind::Assign(assignment) if std::ptr::eq(&assignment.1, rvalue) => Some((block, index, assignment.0.as_local()?)),
            _ => None,
        })
    }) else {
        return false;
    };
    let nb_locals = body.local_decls.len();
    let mut uses = Uses { counts: vec![0; nb_locals], is_used_itself: vec![false; nb_locals], borrowed: Vec::new() };
    uses.visit_body(body);
    // Where it is made, and the one use
    if uses.counts[t.as_usize()] != 2 {
        return false;
    }
    let Some(call) = body.basic_blocks.iter_enumerated().find_map(|(block, data)| is_moved_to_rust_fn(tcx, &data.terminator().kind, t).then_some(block)) else {
        return false;
    };
    match source_of_fresh_ref(body, &uses, block, index, y) {
        // In a loop, the fn that was given t could have kept a pointer to the place.
        Some(Source::Param) => !is_in_loop(body, block),
        Some(Source::Borrow(place)) if !place.is_indirect() => true,
        Some(Source::Borrow(_)) => {
            call == block && body.basic_blocks[block].statements[index + 1..].iter().all(|statement| is_harmless(tcx, body, &uses, &statement.kind))
        }
        None => false,
    }
}

fn is_param(body: &mir::Body<'_>, local: Local) -> bool {
    1 <= local.as_usize() && local.as_usize() <= body.arg_count
}

fn is_mut_ref(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Ref(_, _, ty::Mutability::Mut))
}

/// Whether this is a call of a fn written in Rust, or of a method of a trait, with `move t` as one of its arguments
fn is_moved_to_rust_fn<'tcx>(tcx: TyCtxt<'tcx>, terminator: &TerminatorKind<'tcx>, t: Local) -> bool {
    let TerminatorKind::Call { func, args, .. } = terminator else { return false };
    let Some((callee, _)) = func.const_fn_def() else { return false };
    args.iter().any(|arg| matches!(&arg.node, Operand::Move(place) if place.as_local() == Some(t)))
        && tcx.intrinsic(callee).is_none()
        && !tcx.is_foreign_item(callee)
        && !tcx.is_constructor(callee)
}

fn is_in_loop(body: &mir::Body<'_>, block: BasicBlock) -> bool {
    let mut reached = vec![false; body.basic_blocks.len()];
    let mut todo: Vec<BasicBlock> = body.basic_blocks[block].terminator().successors().collect();
    while let Some(next) = todo.pop() {
        if !std::mem::replace(&mut reached[next.as_usize()], true) {
            todo.extend(body.basic_blocks[next].terminator().successors());
        }
    }
    reached[block.as_usize()]
}

enum Source<'tcx> {
    Param,
    /// An ordinary `&mut` of this place
    Borrow(Place<'tcx>),
}

/// Where the reference `y` comes from, if nothing else is made from it. From there, it may only be moved or unsized, in statements of `block` before
/// `index`.
fn source_of_fresh_ref<'tcx>(body: &mir::Body<'tcx>, uses: &Uses<'tcx>, block: BasicBlock, index: usize, mut y: Local) -> Option<Source<'tcx>> {
    let mut statements = body.basic_blocks[block].statements[..index].iter().rev();
    loop {
        if !is_mut_ref(body.local_decls[y].ty) {
            return None;
        }
        // The one use, and, if it is not a parameter, where it is made
        if is_param(body, y) {
            return (uses.counts[y.as_usize()] == 1).then_some(Source::Param);
        }
        if uses.counts[y.as_usize()] != 2 {
            return None;
        }
        let value = statements.find_map(|statement| match &statement.kind {
            StatementKind::Assign(assignment) if assignment.0.as_local() == Some(y) => Some(&assignment.1),
            _ => None,
        })?;
        match value {
            Rvalue::Ref(_, BorrowKind::Mut { kind: MutBorrowKind::Default }, place) => return Some(Source::Borrow(*place)),
            Rvalue::Use(Operand::Move(from), ..) | Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), Operand::Move(from), _) => {
                y = from.as_local()?
            }
            _ => return None,
        }
    }
}

/// Whether all that the statement does is to compute an integer or the like from places that a reference to another place cannot point to
fn is_harmless<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, uses: &Uses<'tcx>, statement: &StatementKind<'tcx>) -> bool {
    let is_private = |place: &Place<'tcx>| is_private(tcx, body, uses, *place);
    let is_private_operand = |operand: &Operand<'tcx>| match operand {
        Operand::Copy(place) | Operand::Move(place) => is_private(place),
        Operand::Constant(_) => true,
        _ => false,
    };
    match statement {
        StatementKind::Nop => true,
        StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => is_private(&Place::from(*local)),
        StatementKind::Assign(assignment) => {
            let (to, value) = &**assignment;
            // To copy a reference would be an access to what it points to.
            to.as_local().is_some_and(|to| body.local_decls[to].ty.is_integral() || body.local_decls[to].ty.is_bool())
                && is_private(to)
                && match value {
                    Rvalue::Use(operand, ..) | Rvalue::UnaryOp(_, operand) | Rvalue::Cast(CastKind::IntToInt, operand, _) => is_private_operand(operand),
                    Rvalue::BinaryOp(_, operands) => is_private_operand(&operands.0) && is_private_operand(&operands.1),
                    _ => false,
                }
        }
        _ => false,
    }
}

/// Whether the place is in a local, or behind a parameter `p: &mut T`, and no pointer to any of it is made in this fn. In the second case, it is
/// undefined behavior to make another `&mut` to it until the fn returns. But that is only so if T is Unpin and UnsafeUnpin.
fn is_private<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, uses: &Uses<'tcx>, place: Place<'tcx>) -> bool {
    let fields = match place.projection[..] {
        [ProjectionElem::Deref, ref fields @ ..] => {
            let ty::Ref(_, pointee, ty::Mutability::Mut) = body.local_decls[place.local].ty.kind() else { return false };
            // SOUNDNESS: Unpin alone is not enough, because safe code can implement it for a type with a PhantomPinned or an UnsafePinned in it.
            let is_protected = pointee.is_unpin(tcx, body.typing_env(tcx)) && pointee.is_unsafe_unpin(tcx, body.typing_env(tcx));
            if !is_param(body, place.local) || uses.is_used_itself[place.local.as_usize()] || !is_protected {
                return false;
            }
            fields
        }
        ref fields => fields,
    };
    fields.iter().all(|elem| matches!(elem, ProjectionElem::Field(..)))
        && uses.borrowed.iter().all(|borrowed| borrowed.local != place.local || are_disjoint(tcx, body, *borrowed, place))
}

/// Whether the places, which are in the same local, are in different fields of the same struct or tuple
fn are_disjoint<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, place0: Place<'tcx>, place1: Place<'tcx>) -> bool {
    for ((base, elem0), (_, elem1)) in place0.iter_projections().zip(place1.iter_projections()) {
        match (elem0, elem1) {
            (ProjectionElem::Deref, ProjectionElem::Deref) => {}
            (ProjectionElem::Field(field0, _), ProjectionElem::Field(field1, _)) => {
                if field0 != field1 {
                    return !base.ty(&body.local_decls, tcx).ty.is_union();
                }
            }
            _ => return false,
        }
    }
    false
}

/// For each local, how often it occurs, apart from the start and the end of its storage, and whether it occurs other than as the pointer to a place.
/// And all places whose address is taken.
struct Uses<'tcx> {
    counts: Vec<usize>,
    is_used_itself: Vec<bool>,
    borrowed: Vec<Place<'tcx>>,
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: mir::Location) {
        if context.is_use() && !matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
            self.is_used_itself[place.local.as_usize()] = true;
        }
        if matches!(
            context,
            PlaceContext::NonMutatingUse(NonMutatingUseContext::SharedBorrow | NonMutatingUseContext::FakeBorrow | NonMutatingUseContext::RawBorrow)
                | PlaceContext::MutatingUse(MutatingUseContext::Borrow | MutatingUseContext::RawBorrow | MutatingUseContext::Drop)
        ) {
            self.borrowed.push(*place);
        }
        self.super_place(place, context, location);
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _: mir::Location) {
        if context.is_use() {
            self.counts[local.as_usize()] += 1;
        }
    }
}
