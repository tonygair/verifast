//! The lifetimes for which the trait bounds of a callee hold (G302).
//!
//! A fn is verified for the lifetimes for which its trait bounds hold: the body of `fn inner<'x, T: Tr<'x>>` can call `T::get`, whose
//! contract holds for the 'x of the bound. So a call may be checked only for such lifetimes. But MIR erases the lifetimes in a call's
//! generic arguments, and ghost code (or, without ghost arguments, the type checker) chooses them.
//!
//! This module puts a variable in the place of each erased lifetime in the generic arguments, and lets rustc prove the bounds from the
//! where-clauses of the caller and the impls. The bounds hold if the resulting constraints on the variables do. So each variable is
//! - equal to a lifetime of the caller, or to 'static; or
//! - equal to other variables ("tied", see trait_args.rs), but otherwise free; or
//! - free.
//! If the constraints say anything else about a variable, for example `'x: 'y`, or if rustc finds no proof or more than one, the
//! lifetimes are unknown, and the call must be refused.
//!
//! The bounds are those of the callee, with those of the impl or the trait that it is in, and those of the types in the generic
//! arguments: `drop_in_place::<S<'x, T>>` has no bounds, but it runs the `drop` of S, which relies on those of S.
//!
//! The bounds `'x: 'y` and `T: 'x` of the callee are not considered. VeriFast assumes them only if they are in the callee's contract,
//! and then it checks them at the call.

use crate::trait_args::FIRST_TIED;
use rustc_hir::def_id::DefId;
use rustc_infer::infer::region_constraints::ConstraintKind;
use rustc_infer::infer::{RegionVariableOrigin, TyCtxtInferExt};
use rustc_middle::ty::{self, GenericArg, GenericArgsRef, Ty, TyCtxt, TypeFoldable, TypeVisitableExt};
use rustc_span::DUMMY_SP;
use rustc_trait_selection::traits::{Obligation, ObligationCause, ObligationCtxt};
use std::collections::HashMap;

const MAX_REGIONS: usize = 400;

/// Returns `args`, the generic arguments of the fn `def_id` in a body, with what is known about their lifetimes filled in, or None if
/// that is unknown. The lifetimes that are known already, or tied, stay so.
pub fn real_fn_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    def_id: DefId,
    args: GenericArgsRef<'tcx>,
) -> Option<GenericArgsRef<'tcx>> {
    solve(tcx, typing_env, args, |args| {
        let mut clauses = clauses_of(tcx, def_id, args);
        for arg in args {
            add_clauses_of_types(tcx, arg, &mut clauses);
        }
        clauses
    })
}

/// The same for a type whose values are dropped
pub fn real_ty<'tcx>(tcx: TyCtxt<'tcx>, typing_env: ty::TypingEnv<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    solve(tcx, typing_env, ty, |ty| {
        let mut clauses = Vec::new();
        add_clauses_of_types(tcx, ty.into(), &mut clauses);
        clauses
    })
}

fn clauses_of<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, args: GenericArgsRef<'tcx>) -> Vec<ty::Clause<'tcx>> {
    tcx.clauses_of(def_id).instantiate(tcx, args).clauses.into_iter().map(|clause| clause.skip_norm_wip()).collect()
}

/// Adds the bounds of the structs, enums and unions in `arg`, and those that its projections rely on.
fn add_clauses_of_types<'tcx>(tcx: TyCtxt<'tcx>, arg: GenericArg<'tcx>, clauses: &mut Vec<ty::Clause<'tcx>>) {
    for arg in arg.walk() {
        let Some(ty) = arg.as_type() else { continue };
        // Inside a fn pointer type or a trait object. VeriFast's types do not include these parts.
        if ty.has_escaping_bound_vars() {
            continue;
        }
        match *ty.kind() {
            ty::Adt(def, args) => clauses.extend(clauses_of(tcx, def.did(), args)),
            ty::Alias(_, alias) => {
                if let ty::AliasTyKind::Projection { def_id } = alias.kind {
                    clauses.extend(clauses_of(tcx, def_id, alias.args));
                }
            }
            _ => {}
        }
    }
}

/// What a constraint is about
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node<'tcx> {
    Region(ty::Region<'tcx>),
    /// The lifetimes in some type parameter or associated type
    Opaque,
}

/// `Outlives` as a graph: there is an edge from 'a to 'b if 'a: 'b.
#[derive(Default)]
struct Graph<'tcx> {
    nodes: Vec<Node<'tcx>>,
    indices: HashMap<Node<'tcx>, usize>,
    edges: Vec<(usize, usize)>,
}

impl<'tcx> Graph<'tcx> {
    fn node(&mut self, node: Node<'tcx>) -> usize {
        if let Some(index) = self.indices.get(&node) {
            return *index;
        }
        self.nodes.push(node);
        self.indices.insert(node, self.nodes.len() - 1);
        self.nodes.len() - 1
    }

    fn add(&mut self, longer: Node<'tcx>, shorter: Node<'tcx>) {
        let edge = (self.node(longer), self.node(shorter));
        self.edges.push(edge);
    }

    /// The reflexive and transitive closure
    fn closure(&self) -> Vec<Vec<bool>> {
        let n = self.nodes.len();
        let mut successors = vec![Vec::new(); n];
        for (from, to) in &self.edges {
            successors[*from].push(*to);
        }
        (0..n)
            .map(|start| {
                let mut reached = vec![false; n];
                let mut todo = vec![start];
                while let Some(i) = todo.pop() {
                    if !reached[i] {
                        reached[i] = true;
                        todo.extend(&successors[i]);
                    }
                }
                reached
            })
            .collect()
    }
}

fn solve<'tcx, T: TypeFoldable<TyCtxt<'tcx>> + Copy>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    value: T,
    clauses: impl FnOnce(T) -> Vec<ty::Clause<'tcx>>,
) -> Option<T> {
    let infcx = tcx.infer_ctxt().build(typing_env.typing_mode());
    let param_env = typing_env.param_env;

    // A variable for each erased lifetime, and one for those that are tied already
    let mut vars: Vec<ty::Region<'tcx>> = Vec::new();
    let mut tied: HashMap<ty::Region<'tcx>, ty::Region<'tcx>> = HashMap::new();
    let mut fresh = || {
        let var = infcx.next_region_var(RegionVariableOrigin::Misc(DUMMY_SP));
        vars.push(var);
        var
    };
    let open_value = ty::fold_regions(tcx, value, |r, _| match r.kind() {
        ty::ReErased => fresh(),
        ty::ReVar(vid) if vid.as_u32() >= FIRST_TIED => *tied.entry(r).or_insert_with(&mut fresh),
        ty::ReVar(_) => fresh(),
        _ => r,
    });
    if vars.is_empty() {
        return Some(value);
    }
    // 2026-12-23: a closure whose output's lifetimes are tied to its arguments' or captures' (closure_ties.rs) has them there, so that
    // `<C as FnOnce<A>>::Output == U` ties U's lifetimes to A's or C's.
    let open_value = crate::closure_ties::tie_closure_outputs(tcx, open_value)?;

    let ocx = ObligationCtxt::new(&infcx);
    let cause = ObligationCause::dummy();
    let mut relevant = false;
    for clause in clauses(open_value) {
        match clause.kind().skip_binder() {
            ty::ClauseKind::Trait(_) | ty::ClauseKind::Projection(_) => {}
            _ => continue,
        }
        // rustc has checked the others.
        if !clause.has_infer_regions() {
            continue;
        }
        relevant = true;
        let clause = ocx.normalize(&cause, param_env, ty::Unnormalized::new(clause));
        ocx.register_obligation(Obligation::new(tcx, cause.clone(), param_env, clause.as_predicate()));
    }
    if !relevant {
        return Some(value);
    }
    if ocx.evaluate_obligations_error_on_ambiguity().has_errors() {
        return None;
    }

    let mut graph = Graph::default();
    let var_nodes: Vec<usize> = vars.iter().map(|var| graph.node(Node::Region(*var))).collect();
    for obligation in infcx.take_registered_region_obligations() {
        let shorter = Node::Region(obligation.sub_region);
        let ty = infcx.deeply_resolve_ignoring_regions(obligation.sup_type);
        ty::fold_regions(tcx, ty, |r, _| {
            graph.add(Node::Region(r), shorter);
            r
        });
        if ty.has_param() || ty.has_aliases() || ty.has_infer_types() || ty.has_placeholders() {
            graph.add(Node::Opaque, shorter);
        }
    }
    // These are about coroutines, which VeriFast does not support.
    if !infcx.take_registered_region_assumptions().is_empty() {
        return None;
    }
    let constraints = infcx.take_and_reset_region_constraints();
    if !constraints.verifys.is_empty() {
        return None;
    }
    for (constraint, _) in constraints.constraints {
        let (sub, sup) = (Node::Region(constraint.sub), Node::Region(constraint.sup));
        graph.add(sup, sub);
        match constraint.kind {
            ConstraintKind::VarEqVar | ConstraintKind::VarEqReg | ConstraintKind::RegEqReg => graph.add(sub, sup),
            ConstraintKind::VarSubVar
            | ConstraintKind::RegSubVar
            | ConstraintKind::VarSubReg
            | ConstraintKind::RegSubReg => {}
        }
    }
    let static_node = graph.node(Node::Region(tcx.lifetimes.re_static));
    if graph.nodes.len() > MAX_REGIONS {
        return None;
    }
    for i in 0..graph.nodes.len() {
        graph.edges.push((static_node, i));
    }

    let outlives = graph.closure();
    let mut choice: HashMap<ty::Region<'tcx>, ty::Region<'tcx>> = HashMap::new();
    for (var, v) in vars.iter().zip(&var_nodes) {
        let mut real: Option<ty::Region<'tcx>> = None;
        let mut has_other_constraint = false;
        for (i, node) in graph.nodes.iter().enumerate() {
            // Variables that only rustc's proof uses can be chosen as needed.
            let is_internal = matches!(node, Node::Region(r) if r.is_var()) && !var_nodes.contains(&i);
            if is_internal {
                continue;
            }
            match (outlives[*v][i], outlives[i][*v]) {
                (false, false) => {}
                (true, true) => match node {
                    Node::Region(r) if r.is_var() => {}
                    Node::Region(r) if matches!(r.kind(), ty::ReEarlyParam(_) | ty::ReStatic) => {
                        if real.is_some() {
                            return None;
                        }
                        real = Some(*r);
                    }
                    _ => return None,
                },
                (false, true) if i == static_node => {}
                _ => has_other_constraint = true,
            }
        }
        // A constraint between real lifetimes holds, because rustc has checked the program.
        if real.is_none() && has_other_constraint {
            return None;
        }
        let representative = || {
            let first = var_nodes.iter().position(|w| outlives[*v][*w] && outlives[*w][*v]).unwrap();
            ty::Region::new_var(tcx, ty::RegionVid::from_u32(FIRST_TIED + first as u32))
        };
        choice.insert(*var, real.unwrap_or_else(representative));
    }

    let value = ty::fold_regions(tcx, open_value, |r, _| *choice.get(&r).unwrap_or(&r));
    Some(crate::trait_args::erase_untied(tcx, value))
}
