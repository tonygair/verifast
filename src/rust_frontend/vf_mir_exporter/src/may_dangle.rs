//! `#[may_dangle]` in Drop impls.
//!
//! `unsafe impl<#[may_dangle] T> Drop for S<T>` tells rustc that `drop` does not access a T (except by dropping it), so rustc lets an
//! `S<T>` be dropped when lifetimes inside T are over. VeriFast otherwise takes every lifetime in a fn's generic arguments to be alive
//! during the call. So for such an impl, either
//! - the marked type parameter is one through which `drop` cannot reach anything that dangles (see `problem`); VeriFast then verifies
//!   `drop` without assuming that T's lifetimes are alive; or
//! - the impl is refused.

use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::ty::{self, GenericArgKind, Ty, TyCtxt};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

/// The names of the type parameters of `impl_did` (a Drop impl) that are marked `#[may_dangle]`.
pub fn type_params(tcx: TyCtxt<'_>, impl_did: DefId) -> Vec<String> {
    tcx.generics_of(impl_did)
        .own_params
        .iter()
        .filter(|p| p.pure_wrt_drop && matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
        .map(|p| p.name.to_string())
        .collect()
}

thread_local! {
    static PROBLEMS: RefCell<HashMap<DefId, String>> = RefCell::new(HashMap::new());
}

/// Computes `problem` for the destructors among `fns`. To be called before their MIR bodies, and those of the fns they call, are stolen.
pub fn analyze(tcx: TyCtxt<'_>, fns: impl Iterator<Item = LocalDefId>) {
    let Some(drop_trait) = tcx.lang_items().drop_trait() else { return };
    for did in fns.map(|did| did.to_def_id()) {
        if let Some(impl_did) = tcx.impl_of_assoc(did) {
            if tcx.impl_opt_trait_id(impl_did) == Some(drop_trait) {
                if let Some(problem) = compute_problem(tcx, impl_did, did) {
                    PROBLEMS.with(|ps| ps.borrow_mut().insert(did, problem));
                }
            }
        }
    }
}

/// Why VeriFast cannot accept the `#[may_dangle]` attributes of the Drop impl with destructor `drop_did`, if it cannot.
pub fn problem(drop_did: DefId) -> Option<String> {
    PROBLEMS.with(|ps| ps.borrow().get(&drop_did).cloned())
}

fn compute_problem<'tcx>(tcx: TyCtxt<'tcx>, impl_did: DefId, drop_did: DefId) -> Option<String> {
    let marked: Vec<_> = tcx.generics_of(impl_did).own_params.iter().filter(|p| p.pure_wrt_drop).collect();
    if marked.is_empty() {
        return None;
    }
    let self_ty = tcx.type_of(impl_did).skip_binder();
    for p in marked {
        let name = p.name;
        // 1. A lifetime. The invariant of the type can hold a borrow for it, which `drop` could use.
        if !matches!(p.kind, ty::GenericParamDefKind::Type { .. }) {
            return Some(format!("`#[may_dangle] {name}`: not supported on a lifetime parameter"));
        }
        let param = Ty::new_param(tcx, p.index, p.name);
        // 2. A bound gives `drop` (and what it calls) fns that can look inside a T.
        for (clause, _) in tcx.clauses_of(impl_did).clauses {
            let kind = clause.kind().skip_binder();
            let ok = match kind {
                ty::ClauseKind::Trait(t) => {
                    let did = t.trait_ref.def_id;
                    !mentions(t.trait_ref.args, param)
                        || (t.trait_ref.self_ty() == param
                            && t.trait_ref.args.len() == 1
                            && (tcx.trait_is_auto(did)
                                || tcx.lang_items().sized_trait() == Some(did)
                                || tcx.lang_items().meta_sized_trait() == Some(did)
                                || tcx.lang_items().pointee_sized_trait() == Some(did)))
                }
                // Anything else that could be about the parameter.
                ty::ClauseKind::RegionOutlives(_) => true,
                ty::ClauseKind::Projection(pr) => !mentions(pr.projection_term.args, param),
                ty::ClauseKind::ConstArgHasType(..) => true,
                _ => false,
            };
            if !ok {
                return Some(format!(
                    "`#[may_dangle] {name}`: supported only if {name} has no bounds other than Sized, ?Sized and auto traits, but there is `{clause}`"
                ));
            }
        }
        // Nor may the value hold code that can look inside a T: a `fn(&T)`, or a `dyn Trait<T>`.
        let mut code = None;
        parts(tcx, self_ty, &mut HashSet::new(), &mut |part| {
            if matches!(part.kind(), ty::FnPtr(..) | ty::Dynamic(..)) && part.walk().any(|x| x == param.into()) {
                code = Some(part);
            }
        });
        if let Some(code) = code {
            return Some(format!(
                "`#[may_dangle] {name}`: not supported if the type contains a function pointer or a trait object that involves {name}, such as `{code}`"
            ));
        }
        // 3. `drop` may drop a T, and T's destructor may use T's lifetimes. rustc's drop check rules out that these are over only if
        //    the type owns a T (a raw pointer to T does not count).
        let ty::Adt(def, args) = self_ty.kind() else {
            return Some(format!("`#[may_dangle] {name}`: unexpected self type"));
        };
        let owns_param = def
            .all_fields()
            .any(|f| owns(tcx, f.ty(tcx, args).skip_norm_wip(), param, &mut HashSet::new()));
        if !owns_param {
            return Some(format!(
                "`#[may_dangle] {name}`: supported only if the type owns a {name}, in a field or by a PhantomData<{name}>; otherwise the compiler does not check that a {name} can still be dropped"
            ));
        }
    }
    // 4. Specialization lets code without any bound run an impl for a particular type, which can look inside it.
    specialized_call(tcx, impl_did, drop_did)
        .map(|what| format!("`#[may_dangle]`: not supported if `drop`, or something it can call, {what}"))
}

fn mentions<'tcx>(args: ty::GenericArgsRef<'tcx>, param: Ty<'tcx>) -> bool {
    args.iter().any(|a| a.walk().any(|x| x == param.into()))
}

/// Whether rustc's drop check of a value of type `ty` covers dropping a value of type `param`, or requires that `param` is alive.
/// Follows rustc_ty_utils::needs_drop / dropck; a form that is not handled counts as "no".
fn owns<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, param: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
    if ty == param {
        return true;
    }
    if !seen.insert(ty) {
        return false;
    }
    match ty.kind() {
        ty::Tuple(tys) => tys.iter().any(|t| owns(tcx, t, param, seen)),
        ty::Slice(t) => owns(tcx, *t, param, seen),
        ty::Adt(def, args) => {
            if def.is_phantom_data() {
                return owns(tcx, args.type_at(0), param, seen);
            }
            if def.is_manually_drop() || def.is_union() {
                return false;
            }
            // Parameters that the type's own destructor needs alive.
            let item_args = ty::GenericArgs::identity_for_item(tcx, def.did());
            let needed = tcx.destructor_constraints(*def);
            if item_args.iter().zip(args.iter()).any(|(formal, actual)| {
                needed.contains(&formal) && actual.walk().any(|x| x == param.into())
            }) {
                return true;
            }
            def.all_fields().any(|f| owns(tcx, f.ty(tcx, args).skip_norm_wip(), param, seen))
        }
        _ => false,
    }
}

/// Calls `f` on each type that a value of type `ty` is made of or points to: the types in `ty` and, for each struct, enum and union among
/// them, the types of its fields, and so on. Not on those inside a PhantomData, which has no value.
fn parts<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>, f: &mut dyn FnMut(Ty<'tcx>)) {
    let mut todo = vec![ty];
    while let Some(ty) = todo.pop() {
        if !seen.insert(ty) {
            continue;
        }
        f(ty);
        match ty.kind() {
            ty::Adt(def, _) if def.is_phantom_data() => (),
            ty::Adt(def, args) => {
                todo.extend(args.types());
                // A type that grows as it is unfolded (`struct A<T>(Option<Box<A<(T, T)>>>)`) would never end.
                if seen.len() < 10_000 {
                    todo.extend(def.all_fields().map(|field| field.ty(tcx, args).skip_norm_wip()));
                }
            }
            _ => todo.extend(ty.walk().skip(1).filter_map(|a| a.as_type())),
        }
    }
}

/// Which generic parameters of a fn can stand for a type that involves a marked parameter.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Marked {
    These(Vec<u32>),
    All,
}

impl Marked {
    fn involves<'tcx>(&self, arg: ty::GenericArg<'tcx>) -> bool {
        arg.walk().any(|x| match x.kind() {
            GenericArgKind::Type(t) => match (t.kind(), self) {
                (ty::Param(p), Marked::These(ps)) => ps.contains(&p.index),
                (ty::Param(_), Marked::All) => true,
                _ => false,
            },
            _ => false,
        })
    }
}

struct MentionedItems<'tcx> {
    tcx: TyCtxt<'tcx>,
    items: Vec<(DefId, ty::GenericArgsRef<'tcx>)>,
    types: Vec<Ty<'tcx>>,
    /// The operand types of casts to something with a trait object in it.
    unsized_to_dyn: Vec<(Ty<'tcx>, Ty<'tcx>)>,
    local_types: Vec<Ty<'tcx>>,
}

impl<'tcx> MentionedItems<'tcx> {
    fn visit(&mut self, body: &mir::Body<'tcx>) {
        self.local_types = body.local_decls.iter().map(|d| d.ty).collect();
        self.visit_body(body);
    }
    fn place_ty(&self, p: &mir::Place<'tcx>) -> Ty<'tcx> {
        p.projection
            .iter()
            .fold(mir::PlaceTy::from_ty(self.local_types[p.local.as_usize()]), |t, e| t.projection_ty(self.tcx, e))
            .ty
    }
    fn add(&mut self, t: Ty<'tcx>) {
        self.types.push(t);
        for a in t.walk() {
            if let GenericArgKind::Type(t) = a.kind() {
                match t.kind() {
                    ty::FnDef(did, args) => self.items.push((*did, args.skip_binder())),
                    ty::Closure(did, args) => self.items.push((*did, args)),
                    _ => (),
                }
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for MentionedItems<'tcx> {
    fn visit_const_operand(&mut self, c: &mir::ConstOperand<'tcx>, _: mir::Location) {
        self.add(c.const_.ty());
    }
    fn visit_local_decl(&mut self, _: mir::Local, d: &mir::LocalDecl<'tcx>) {
        self.add(d.ty);
    }
    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        if let mir::Rvalue::Cast(_, operand, to) = rvalue {
            if to.walk().any(|x| matches!(x.kind(), GenericArgKind::Type(t) if matches!(t.kind(), ty::Dynamic(..)))) {
                let from = match operand {
                    mir::Operand::Copy(p) | mir::Operand::Move(p) => self.place_ty(p),
                    _ => *to,
                };
                self.unsized_to_dyn.push((from, *to));
            }
        }
        self.super_rvalue(rvalue, location);
    }
}

/// Follows the calls that `drop_did` can make whose generic arguments involve a marked parameter of its impl; code that is not given a T
/// this way cannot look inside one. Conservative: calls are followed through every local fn, closure and impl that is mentioned, and
/// through the destructor of every type that is part of the type of a variable. Returns a problem if one of them
/// - calls a trait fn with a specializable impl (`default fn`), which can be one for a particular T; or
/// - makes a trait object from a value that involves T, whose calls cannot be followed.
fn specialized_call(tcx: TyCtxt<'_>, impl_did: DefId, drop_did: DefId) -> Option<String> {
    let marked = tcx.generics_of(impl_did).own_params.iter().filter(|p| p.pure_wrt_drop).map(|p| p.index).collect();
    let mut todo: Vec<(LocalDefId, Marked)> = vec![(drop_did.expect_local(), Marked::These(marked))];
    let mut seen: HashSet<(LocalDefId, Marked)> = HashSet::new();
    while let Some((did, marked)) = todo.pop() {
        // Constructors have no code of their own; required trait fns have no body.
        let is_fn = matches!(
            tcx.def_kind(did),
            rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn | rustc_hir::def::DefKind::Closure
        );
        if !is_fn || !tcx.is_mir_available(did.to_def_id()) || !seen.insert((did, marked.clone())) {
            continue;
        }
        let mut mentioned = MentionedItems { tcx, items: vec![], types: vec![], unsized_to_dyn: vec![], local_types: vec![] };
        let body = tcx.mir_drops_elaborated_and_const_checked(did);
        if body.is_stolen() {
            // E.g. a const fn that the compiler has already evaluated.
            mentioned.visit(tcx.optimized_mir(did));
        } else {
            mentioned.visit(&body.borrow());
        }
        if let Some((_, to)) = mentioned.unsized_to_dyn.iter().find(|(from, _)| marked.involves((*from).into())) {
            return Some(format!("makes a trait object (`{to}`) from a value that can dangle"));
        }
        let mut seen_types = HashSet::new();
        for ty in mentioned.types {
            parts(tcx, ty, &mut seen_types, &mut |part| {
                if let ty::Adt(def, _) = part.kind() {
                    if marked.involves(part.into()) {
                        todo.extend(def.destructor(tcx).and_then(|d| d.did.as_local()).map(|d| (d, Marked::All)));
                    }
                }
            });
        }
        for (item, args) in mentioned.items {
            if !args.iter().any(|a| marked.involves(a)) {
                continue;
            }
            if let Some(trait_did) = tcx.trait_of_assoc(item) {
                for impl_did in tcx.all_impls(trait_did) {
                    for impl_item in tcx.associated_items(impl_did).in_definition_order() {
                        if impl_item.trait_item_def_id() == Some(item) {
                            if tcx.defaultness(impl_item.def_id).is_default() {
                                return Some(format!("calls `{}`, which has specialized impls", tcx.def_path_str(item)));
                            }
                            todo.extend(impl_item.def_id.as_local().map(|d| (d, Marked::All)));
                        }
                    }
                }
            }
            // The callee's parameters, its parent's first, are numbered as the arguments are.
            let callee_marked =
                args.iter().enumerate().filter(|(_, a)| marked.involves(*a)).map(|(i, _)| i as u32).collect();
            todo.extend(item.as_local().map(|d| (d, Marked::These(callee_marked))));
        }
    }
    None
}
