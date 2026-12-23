//! Ties between the lifetimes of a closure's output and those of its arguments and captures (2026-12-23).
//!
//! MIR erases every region, so the exporter cannot see that a closure such as `|(chunk, rest)| { self.v = rest; chunk }` returns a
//! reference with the lifetime of its argument. The borrow checker can: it is run once more, before the normal run, on each typeck root
//! that has closures (`get_bodies_with_borrowck_facts`, whose bodies still have their region variables), and its outlives constraints
//! (Polonius' `subset_base`, sup -> sub) say from which regions of the inputs a region of the output gets its loans.
//!
//! A *tie* says: this region occurrence of the output is that occurrence of the arguments or of the captures. The occurrences are
//! counted in the order in which the translator names the regions of a closure body (`name_closure_regions` in vf_mir_translator.ml):
//! the arguments after the environment, each type walked through `&`, ADT arguments, tuples, slices, raw pointers and arrays (regions
//! elsewhere, e.g. in a fn pointer, are not named), then the captures in the environment's closure type, walked the same way. Each output
//! occurrence is tied to the first argument occurrence, else the first capture occurrence, whose region reaches it.
//!
//! Nothing here is trusted: a tie only chooses the lifetime for which the translator verifies the body's output (a wrong tie makes the
//! body fail), and every call that relies on the closure's `Fn*` bound must name the output's lifetime as the tied one (callee_bounds.rs,
//! `tie_closure_outputs`). If an output occurrence is reached by no input occurrence, or the output has a region that the translator does
//! not name, the closure has no ties, and its bound stays refused (merged_types.rs, `closure_determines_output`).

use rustc_borrowck::consumers::{get_bodies_with_borrowck_facts, ConsumerOptions};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir;
use rustc_middle::ty::{self, GenericArgKind, Ty, TyCtxt};
use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, OnceLock};

/// Where a tied output region is: the n-th region occurrence of the arguments, or of the captures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tie {
    Arg(usize),
    Capture(usize),
}

impl Tie {
    /// As exported (`Body.closureOutputTies`): "a<n>" or "c<n>"
    pub fn to_text(self) -> String {
        match self {
            Tie::Arg(n) => format!("a{n}"),
            Tie::Capture(n) => format!("c{n}"),
        }
    }
}

type MirBorrowck = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> rustc_middle::queries::mir_borrowck::ProvidedValue<'tcx>;

static ORIGINAL_MIR_BORROWCK: OnceLock<MirBorrowck> = OnceLock::new();

/// For each closure of this crate whose output has regions: its ties, one per output occurrence, or None if it has none.
static TIES: Mutex<Option<HashMap<LocalDefId, Option<Vec<Tie>>>>> = Mutex::new(None);

/// To be called from `Config::override_queries`.
pub fn override_mir_borrowck(providers: &mut rustc_middle::util::Providers) {
    let _ = ORIGINAL_MIR_BORROWCK.set(providers.queries.mir_borrowck);
    providers.queries.mir_borrowck = mir_borrowck;
}

fn mir_borrowck<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> rustc_middle::queries::mir_borrowck::ProvidedValue<'tcx> {
    let has_closures = tcx.nested_bodies_within(def).iter().any(|nested| tcx.is_closure_like(nested.to_def_id()));
    if has_closures && !tcx.is_trivial_const(def) {
        let bodies = get_bodies_with_borrowck_facts(tcx, def, ConsumerOptions::PoloniusInputFacts);
        let mut found = Vec::new();
        for (id, facts) in &bodies {
            if tcx.is_closure_like(id.to_def_id()) {
                found.push((*id, ties_of(tcx, &facts.body, facts.input_facts.as_deref())));
            }
        }
        let mut table = TIES.lock().unwrap();
        let table = table.get_or_insert_with(HashMap::new);
        for (id, ties) in found {
            table.insert(id, ties);
        }
    }
    (ORIGINAL_MIR_BORROWCK.get().expect("mir_borrowck override not installed"))(tcx, def)
}

/// The ties of a closure of this crate whose output has regions; None if it has none (or is not known).
pub fn ties(def_id: DefId) -> Option<Vec<Tie>> {
    let local = def_id.as_local()?;
    TIES.lock().unwrap().as_ref()?.get(&local).cloned().flatten()
}

/// The region occurrences of a type, in the translator's order (see the module comment). `in_capture`: inside a capture's type, where a
/// closure type is not walked into.
pub fn walk<'tcx>(ty: Ty<'tcx>, out: &mut Vec<ty::Region<'tcx>>, caps: &mut Vec<ty::Region<'tcx>>, in_capture: bool) {
    match *ty.kind() {
        ty::Ref(r, inner, _) => {
            if in_capture { caps.push(r) } else { out.push(r) }
            walk(inner, out, caps, in_capture);
        }
        ty::Adt(_, args) => {
            for arg in args.iter() {
                match arg.kind() {
                    GenericArgKind::Lifetime(r) => {
                        if in_capture { caps.push(r) } else { out.push(r) }
                    }
                    GenericArgKind::Type(t) => walk(t, out, caps, in_capture),
                    GenericArgKind::Const(_) => {}
                }
            }
        }
        ty::Tuple(tys) => {
            for t in tys.iter() {
                walk(t, out, caps, in_capture);
            }
        }
        ty::Slice(t) | ty::RawPtr(t, _) | ty::Array(t, _) => walk(t, out, caps, in_capture),
        ty::Closure(_, args) if !in_capture => {
            let mut dummy = Vec::new();
            for t in args.as_closure().upvar_tys().iter() {
                walk(t, &mut dummy, caps, true);
            }
        }
        _ => {}
    }
}

/// The regions of the environment's type that the translator names as captures: those in the closure type's captures. The region of
/// the environment reference itself is `'_closure_env`, not a capture.
pub fn env_captures<'tcx>(env_ty: Ty<'tcx>) -> Vec<ty::Region<'tcx>> {
    let closure_ty = match *env_ty.kind() {
        ty::Ref(_, inner, _) => inner,
        _ => env_ty,
    };
    let mut args = Vec::new();
    let mut caps = Vec::new();
    walk(closure_ty, &mut args, &mut caps, false);
    caps
}

fn region_count<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> usize {
    let mut n = 0;
    tcx.for_each_free_region(&ty, |_| n += 1);
    n
}

fn ties_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    facts: Option<&rustc_borrowck::consumers::PoloniusInput>,
) -> Option<Vec<Tie>> {
    let facts = facts?;
    let output_ty = body.local_decls[mir::RETURN_PLACE].ty;
    let mut outputs = Vec::new();
    let mut nested_caps = Vec::new();
    walk(output_ty, &mut outputs, &mut nested_caps, false);
    if outputs.is_empty() {
        return None;
    }
    // Every region of the output must be one that the translator names.
    if !nested_caps.is_empty() || outputs.len() != region_count(tcx, output_ty) {
        return None;
    }
    let mut args = Vec::new();
    let mut ignored = Vec::new();
    for local in body.args_iter().skip(1) {
        walk(body.local_decls[local].ty, &mut args, &mut ignored, false);
    }
    let env = body.args_iter().next()?;
    let caps = env_captures(body.local_decls[env].ty);
    let vid = |r: ty::Region<'tcx>| match r.kind() {
        ty::ReVar(vid) => Some(vid.as_usize()),
        _ => None,
    };
    let mut successors: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut seen_edges: HashSet<(usize, usize)> = HashSet::new();
    for (sup, sub, _) in &facts.subset_base {
        let edge = (sup.as_usize(), sub.as_usize());
        if edge.0 != edge.1 && seen_edges.insert(edge) {
            successors.entry(edge.0).or_default().push(edge.1);
        }
    }
    let reaches = |from: usize, to: usize| {
        let mut todo = vec![from];
        let mut reached = HashSet::new();
        while let Some(r) = todo.pop() {
            if r == to {
                return true;
            }
            if reached.insert(r) {
                if let Some(next) = successors.get(&r) {
                    todo.extend(next);
                }
            }
        }
        false
    };
    let mut ties = Vec::new();
    for output in outputs {
        let o = vid(output)?;
        let tie = args
            .iter()
            .position(|a| vid(*a).is_some_and(|a| reaches(a, o)))
            .map(Tie::Arg)
            .or_else(|| caps.iter().position(|c| vid(*c).is_some_and(|c| reaches(c, o))).map(Tie::Capture))?;
        ties.push(tie);
    }
    Some(ties)
}

/// Puts, in each closure type with ties in `value`, the tied argument or capture region in the place of each region of the
/// signature's output (callee_bounds.rs, before rustc solves a callee's bounds). So rustc equates the lifetime of the output, wherever
/// the bounds need it (`<C as FnOnce<A>>::Output == U`), with that of the argument or capture: the exporter then exports them as
/// tied, and VeriFast makes the ghost generic arguments give them one lifetime. That is what the body was verified for (see the
/// translator's `name_closure_regions`). None if this cannot be done for a closure with ties: then the call must be refused.
pub fn tie_closure_outputs<'tcx, T: ty::TypeFoldable<TyCtxt<'tcx>>>(tcx: TyCtxt<'tcx>, value: T) -> Option<T> {
    let mut folder = OutputTier { tcx, failed: false };
    let value = value.fold_with(&mut folder);
    (!folder.failed).then_some(value)
}

struct OutputTier<'tcx> {
    tcx: TyCtxt<'tcx>,
    failed: bool,
}

impl<'tcx> ty::TypeFolder<TyCtxt<'tcx>> for OutputTier<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_ty(&mut self, t: Ty<'tcx>) -> Ty<'tcx> {
        use ty::TypeSuperFoldable;
        let t = t.super_fold_with(self);
        let ty::Closure(def_id, args) = *t.kind() else { return t };
        let Some(ties) = ties(def_id) else { return t };
        match tied_closure(self.tcx, def_id, args, &ties) {
            Some(t) => t,
            None => {
                self.failed = true;
                t
            }
        }
    }
}

fn tied_closure<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, args: ty::GenericArgsRef<'tcx>, ties: &[Tie]) -> Option<Ty<'tcx>> {
    let closure = args.as_closure();
    let sig = closure.sig().skip_binder();
    let mut arg_regions = Vec::new();
    let mut ignored = Vec::new();
    // The signature is tupled: its one input is the tuple of the closure's arguments, walked as the body's arguments one after the other.
    for input in sig.inputs() {
        walk(*input, &mut arg_regions, &mut ignored, false);
    }
    let mut cap_regions = Vec::new();
    for upvar in closure.upvar_tys().iter() {
        walk(upvar, &mut ignored, &mut cap_regions, true);
    }
    let mut output_regions = Vec::new();
    let mut nested = Vec::new();
    walk(sig.output(), &mut output_regions, &mut nested, false);
    if output_regions.len() != ties.len() || !nested.is_empty() {
        return None;
    }
    let mut map: HashMap<ty::Region<'tcx>, ty::Region<'tcx>> = HashMap::new();
    for (output, tie) in output_regions.iter().zip(ties) {
        let target = match tie {
            Tie::Arg(n) => *arg_regions.get(*n)?,
            Tie::Capture(n) => *cap_regions.get(*n)?,
        };
        match output.kind() {
            // Bound in the signature: rustc relates it to the inputs already.
            ty::ReBound(..) => {}
            ty::ReVar(_) => {
                // Each erased region got a variable of its own (callee_bounds.rs), so this one is in this place only, unless it was tied
                // already; then the tie stands for all of its places.
                if map.insert(*output, target).is_some_and(|other| other != target) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let sig_ty = ty::fold_regions(tcx, closure.sig_as_fn_ptr_ty(), |r, _| *map.get(&r).unwrap_or(&r));
    let new_args = ty::ClosureArgs::new(
        tcx,
        ty::ClosureArgsParts {
            parent_args: closure.parent_args(),
            closure_kind_ty: closure.kind_ty(),
            closure_sig_as_fn_ptr_ty: sig_ty,
            tupled_upvars_ty: closure.tupled_upvars_ty(),
        },
    )
    .args;
    Some(Ty::new_closure(tcx, def_id, new_args))
}
