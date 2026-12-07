//! What the refinement checker loses when it inlines a call (G330).
//!
//! A call does two things with the references (and boxes) that it is given, also those in the fields of its arguments. They must be valid when the
//! call starts, even if the callee does not use them. And until the call returns, nothing may access their memory in a way that conflicts with them,
//! again even if they are not used any more. If the refinement checker writes out the callee's body in place of a call in the original program, both
//! are gone. The original can then have undefined behavior that the verified program does not have.
//!
//! So this module finds out for each closure whether nothing is lost. That is so if
//! - its parameters and captures contain no references and no boxes; or
//! - those that they do contain are shared references, and
//!   - each of them is valid when the call starts, in the inlined version too: it is a capture that is borrowed right before the call, or the body
//!     always reads all the memory that it points to; and
//!   - the body writes to no memory but its own locals. Then nothing conflicts with a shared reference. The fns that it calls must do the same.
//! It does not matter here through what the body would write: a write through another reference is as bad as one through a raw pointer, because the
//! protected reference need not be used after it.
//!
//! Also, the closure must not need to be dropped (G332).
//!
//! This is only about the original program. Inlining a call in the verified program loses checks that the verified program passes. So it is not needed
//! for the `__VeriFast_wrapper` fns: the refinement checker refuses an original program that has one. The other fns that the checker inlines are those
//! of the standard library in its `fns_to_be_inlined`. Apart from the closures that they are given, these run no code that could conflict.

use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{self, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::Span;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

thread_local! {
    static PROBLEMS: RefCell<HashMap<DefId, String>> = RefCell::new(HashMap::new());
}

/// Why the refinement checker must not inline calls of this closure or fn in the original program; "" if it may.
pub fn problem(def_id: DefId) -> String {
    PROBLEMS.with_borrow(|problems| problems.get(&def_id).cloned().unwrap_or_default())
}

pub fn analyze<'tcx>(tcx: TyCtxt<'tcx>, bodies: &[(mir::Body<'tcx>, Span)]) {
    let bodies: HashMap<DefId, &mir::Body<'tcx>> = bodies.iter().map(|(body, _)| (body.source.def_id(), body)).collect();
    let analysis = Analysis { tcx, bodies };
    let mut problems = HashMap::new();
    for (def_id, body) in &analysis.bodies {
        if tcx.def_kind(*def_id) == DefKind::Closure {
            if let Err(message) = analysis.check_closure(*def_id, body) {
                problems.insert(*def_id, message);
            }
        }
    }
    PROBLEMS.set(problems);
}

/// The references and boxes in the fields of a value
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Refs {
    None,
    Shared,
    /// A mutable reference or a box, or a type that can contain one
    Mutable,
}

struct Analysis<'tcx, 'b> {
    tcx: TyCtxt<'tcx>,
    bodies: HashMap<DefId, &'b mir::Body<'tcx>>,
}

impl<'tcx, 'b> Analysis<'tcx, 'b> {
    /// Not what is behind a reference or raw pointer: a call does nothing with that.
    fn refs_in(&self, env: ty::TypingEnv<'tcx>, ty: Ty<'tcx>, depth: usize) -> Refs {
        if depth > 32 {
            return Refs::Mutable;
        }
        let ty = match self.tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(ty)) {
            Ok(ty) => ty,
            Err(_) => return Refs::Mutable,
        };
        let max = |tys: &mut dyn Iterator<Item = Ty<'tcx>>| tys.map(|ty| self.refs_in(env, ty, depth + 1)).max().unwrap_or(Refs::None);
        match ty.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => Refs::None,
            ty::RawPtr(..) | ty::FnDef(..) | ty::FnPtr(..) => Refs::None,
            ty::Ref(_, _, mir::Mutability::Not) => Refs::Shared,
            ty::Adt(def, _) if def.is_box() => Refs::Mutable,
            ty::Adt(def, args) => max(&mut def.all_fields().map(|f| f.ty(self.tcx, args).skip_normalization())),
            ty::Tuple(tys) => max(&mut tys.iter()),
            ty::Array(ty, _) | ty::Slice(ty) | ty::Pat(ty, _) => self.refs_in(env, *ty, depth + 1),
            ty::Closure(_, args) => max(&mut args.as_closure().upvar_tys().iter()),
            // Mutable references, type parameters, projections, trait objects etc.
            _ => Refs::Mutable,
        }
    }

    fn check_closure(&self, def_id: DefId, body: &mir::Body<'tcx>) -> Result<(), String> {
        let tcx = self.tcx;
        let env = body.typing_env(tcx);
        let mut any = false;
        let closure_ty = tcx.type_of(def_id).skip_binder();
        let ty::Closure(_, args) = closure_ty.kind() else { return Err("it is not an ordinary closure".to_owned()) };
        // SOUNDNESS (G332): the checker's versions of Option::map etc. do not drop the closure. The real ones do, also if they do not call it.
        if closure_ty.needs_drop(tcx, env) {
            return Err("dropping it could run code or free memory".to_owned());
        }
        let captures = tcx.closure_captures(def_id.expect_local());
        let upvar_tys = args.as_closure().upvar_tys();
        if captures.len() != upvar_tys.len() {
            return Err("its captures are not known".to_owned());
        }
        for (capture, ty) in captures.iter().zip(upvar_tys.iter()) {
            match (self.refs_in(env, ty, 0), capture.info.capture_kind) {
                (Refs::None, _) => {}
                (Refs::Shared, ty::UpvarCapture::ByRef(ty::BorrowKind::Immutable)) => any = true,
                (Refs::Shared, _) => return Err("a value that it captures contains a reference".to_owned()),
                (Refs::Mutable, _) => return Err("a capture is or can contain a mutable reference or a box".to_owned()),
            }
        }
        if any {
            self.check_borrowed_right_before_call(def_id)?;
        }
        // The first parameter of a closure's body is the closure itself.
        for param in body.args_iter().skip(1) {
            let ty = body.local_decls[param].ty;
            match self.refs_in(env, ty, 0) {
                Refs::None => {}
                Refs::Shared => {
                    any = true;
                    if !ty.is_ref() {
                        return Err("a parameter contains a reference".to_owned());
                    }
                    if !self.always_reads_all(body, param) {
                        return Err("a parameter is a reference, and the body does not start by reading all that it points to".to_owned());
                    }
                }
                Refs::Mutable => return Err("a parameter is or can contain a mutable reference or a box".to_owned()),
            }
        }
        if any {
            self.check_writes_nothing(def_id, &mut HashSet::new())
                .map_err(|message| format!("it is given a reference, and {}", message))?;
        }
        Ok(())
    }

    /// Whether the code that always runs copies `*param` as a whole
    fn always_reads_all(&self, body: &mir::Body<'tcx>, param: mir::Local) -> bool {
        let mut block = mir::START_BLOCK;
        let mut visited = HashSet::new();
        while visited.insert(block) {
            let data = &body.basic_blocks[block];
            for statement in &data.statements {
                let StatementKind::Assign(assign) = &statement.kind else { continue };
                let (lhs, rvalue) = &**assign;
                if let Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..) = rvalue {
                    if place.local == param && matches!(place.projection[..], [ProjectionElem::Deref]) {
                        return true;
                    }
                }
                if lhs.local == param {
                    return false;
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Goto { target } => block = *target,
                _ => return false,
            }
        }
        false
    }

    /// The closure must be created in one place only, for a call that ends the same block. From the first borrow of a capture on, the block must not
    /// do anything that could make the borrows invalid.
    fn check_borrowed_right_before_call(&self, closure: DefId) -> Result<(), String> {
        let error = || Err("it captures a reference that is not borrowed right before the call".to_owned());
        let mut creations = Vec::new();
        for body in self.bodies.values() {
            for data in body.basic_blocks.iter() {
                for (i, statement) in data.statements.iter().enumerate() {
                    if let StatementKind::Assign(assign) = &statement.kind {
                        if let Rvalue::Aggregate(kind, operands) = &assign.1 {
                            if matches!(**kind, mir::AggregateKind::Closure(did, _) if did == closure) {
                                creations.push((*body, data, i, assign.0, operands));
                            }
                        }
                    }
                }
            }
        }
        let [(body, data, creation, closure_place, operands)] = creations[..] else { return error() };
        let TerminatorKind::Call { args, .. } = &data.terminator().kind else { return error() };
        if !closure_place.projection.is_empty() || !args.iter().any(|arg| matches!(arg.node, Operand::Move(place) if place == closure_place)) {
            return error();
        }
        let env = body.typing_env(self.tcx);
        let mut first = creation;
        for operand in operands.iter() {
            if self.refs_in(env, operand.ty(&body.local_decls, self.tcx), 0) == Refs::None {
                continue;
            }
            let Operand::Move(place) = operand else { return error() };
            let borrow = data.statements[..creation].iter().rposition(|statement| {
                matches!(&statement.kind, StatementKind::Assign(assign) if assign.0 == *place && matches!(assign.1, Rvalue::Ref(_, mir::BorrowKind::Shared, _)))
            });
            let Some(borrow) = borrow else { return error() };
            first = first.min(borrow);
        }
        let address_taken = address_taken_locals(body);
        for statement in &data.statements[first..] {
            let is_harmless = match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (lhs, rvalue) = &**assign;
                    !lhs.is_indirect()
                        && !address_taken.contains(&lhs.local)
                        && mutably_borrowed_place(rvalue).is_none()
                }
                StatementKind::StorageLive(_) | StatementKind::Nop => true,
                StatementKind::StorageDead(local) => !address_taken.contains(local),
                _ => false,
            };
            if !is_harmless {
                return error();
            }
        }
        Ok(())
    }

    /// Checks that the fn writes to no memory but its own locals, and that the fns it calls don't either.
    fn check_writes_nothing(&self, def_id: DefId, visited: &mut HashSet<DefId>) -> Result<(), String> {
        let tcx = self.tcx;
        if !visited.insert(def_id) {
            return Ok(()); // Being checked, or checked already
        }
        let Some(body) = self.bodies.get(&def_id) else {
            return Err(format!("the body of {} is not known", tcx.def_path_str(def_id)));
        };
        let env = body.typing_env(tcx);
        let name = || tcx.def_path_str(def_id);
        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                match &statement.kind {
                    StatementKind::Assign(assign) => {
                        let (lhs, rvalue) = &**assign;
                        if lhs.is_indirect() {
                            return Err(format!("{} writes to memory", name()));
                        }
                        if mutably_borrowed_place(rvalue).is_some_and(|place| place.is_indirect()) {
                            return Err(format!("{} makes a mutable reference or raw pointer to memory", name()));
                        }
                    }
                    StatementKind::SetDiscriminant { place, .. } if !place.is_indirect() => {}
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::FakeRead(..)
                    | StatementKind::PlaceMention(..)
                    | StatementKind::AscribeUserType(..)
                    | StatementKind::Coverage(..)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => {}
                    _ => return Err(format!("{} contains a statement that could write to memory", name())),
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::UnwindResume
                | TerminatorKind::UnwindTerminate(_)
                | TerminatorKind::Assert { .. }
                | TerminatorKind::FalseEdge { .. }
                | TerminatorKind::FalseUnwind { .. } => {}
                TerminatorKind::Drop { place, .. } if !place.ty(&body.local_decls, tcx).ty.needs_drop(tcx, env) => {}
                TerminatorKind::Call { func, args, destination, .. } => {
                    if destination.is_indirect() {
                        return Err(format!("{} writes to memory", name()));
                    }
                    let arg_tys: Vec<_> = args.iter().map(|arg| arg.node.ty(&body.local_decls, tcx)).collect();
                    self.check_callee_writes_nothing(env, func.ty(&body.local_decls, tcx), &arg_tys, visited)
                        .map_err(|message| format!("{} {}", name(), message))?;
                }
                _ => return Err(format!("{} could write to memory, e.g. by dropping a value", name())),
            }
        }
        Ok(())
    }

    fn check_callee_writes_nothing(
        &self,
        env: ty::TypingEnv<'tcx>,
        func: Ty<'tcx>,
        arg_tys: &[Ty<'tcx>],
        visited: &mut HashSet<DefId>,
    ) -> Result<(), String> {
        let tcx = self.tcx;
        let ty::FnDef(def_id, args) = func.kind() else { return Err("calls a fn pointer".to_owned()) };
        let unknown = || Err(format!("calls {}, which could be any code", tcx.def_path_str(*def_id)));
        let Some(args) = args.no_bound_vars() else { return unknown() };
        let Ok(args) = tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(args)) else { return unknown() };
        let callee = match ty::Instance::try_resolve(tcx, env, *def_id, args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(callee), .. })) => callee,
            _ => return unknown(),
        };
        if callee.is_local() {
            return self.check_writes_nothing(callee, visited).map_err(|message| format!("calls a fn: {}", message));
        }
        // The only impl of Into in core is `impl<T, U: From<T>> Into<U> for T`, and its `into` is just `U::from(self)`.
        let into = tcx.get_diagnostic_item(rustc_span::sym::Into);
        if into.is_some() && tcx.trait_of_assoc(*def_id) == into && into.is_some_and(|into| into.krate == callee.krate) {
            let from = tcx.get_diagnostic_item(rustc_span::sym::From).and_then(|from| tcx.associated_item_def_ids(from).first().copied());
            let Some(from) = from else { return unknown() };
            let from = Ty::new_fn_def(tcx, from, ty::Binder::dummy(tcx.mk_args(&[args[1], args[0]])));
            return self.check_callee_writes_nothing(env, from, arg_tys, visited);
        }
        // TRUSTED: the body of `<TryReserveError as From<TryReserveErrorKind>>::from` in alloc is `Self { kind }`.
        let is_in_alloc = |def_id: DefId| tcx.lang_items().owned_box().is_some_and(|owned_box| owned_box.krate == def_id.krate);
        let is_alloc_type = |ty: Ty<'tcx>, path: &str| {
            ty.ty_adt_def().is_some_and(|def| is_in_alloc(def.did()) && tcx.def_path(def.did()).to_string_no_crate_verbose() == path)
        };
        let from = tcx.get_diagnostic_item(rustc_span::sym::From);
        if from.is_some()
            && tcx.trait_of_assoc(*def_id) == from
            && is_in_alloc(callee)
            && is_alloc_type(args.type_at(0), "::collections::TryReserveError")
            && is_alloc_type(args.type_at(1), "::collections::TryReserveErrorKind")
        {
            return Ok(());
        }
        if tcx.lang_items().sized_trait().is_some_and(|sized| sized.krate == callee.krate) {
            // A safe fn of core that is given only numbers, such as `usize::from(x)`
            let is_scalar = |ty: Ty<'tcx>| ty.is_integral() || ty.is_floating_point() || ty.is_bool() || ty.is_char();
            if tcx.fn_sig(callee).skip_binder().safety().is_safe() && args.types().all(is_scalar) && arg_tys.iter().all(|ty| is_scalar(*ty)) {
                return Ok(());
            }
            // TRUSTED: these write to no memory, and they run no code of other crates.
            let path = tcx.def_path_str(callee);
            if TRUSTED_CORE_FNS.contains(&path.split_once("::").map_or("", |(_, path)| path)) {
                return Ok(());
            }
        }
        Err(format!("calls {}, which is not known to write nothing", tcx.def_path_str(callee)))
    }
}

/// The paths after `core::` or `std::`. The index types of `get_unchecked` are all in core, because SliceIndex is sealed.
const TRUSTED_CORE_FNS: &[&str] = &[
    "mem::MaybeUninit::<T>::assume_init",
    "slice::<impl [T]>::get_unchecked",
    "str::<impl str>::get_unchecked",
];

/// Making a mutable reference or a `*mut` raw pointer to a place can make other references to it invalid, like a write.
fn mutably_borrowed_place<'tcx>(rvalue: &Rvalue<'tcx>) -> Option<Place<'tcx>> {
    match rvalue {
        Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, place) | Rvalue::RawPtr(mir::RawPtrKind::Mut, place) => Some(*place),
        _ => None,
    }
}

/// The locals that a reference or raw pointer is made to
fn address_taken_locals(body: &mir::Body<'_>) -> HashSet<mir::Local> {
    let mut result = HashSet::new();
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            if let StatementKind::Assign(assign) = &statement.kind {
                let place: Option<Place<'_>> = match &assign.1 {
                    Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => Some(*place),
                    _ => None,
                };
                if let Some(place) = place.filter(|place| !place.is_indirect()) {
                    result.insert(place.local);
                }
            }
        }
    }
    result
}
