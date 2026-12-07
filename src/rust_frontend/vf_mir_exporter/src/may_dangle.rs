//! `#[may_dangle]` in Drop impls (G222).
//!
//! `unsafe impl<#[may_dangle] T> Drop for S<T>` tells rustc that `drop` does not access a T (except by dropping it), so rustc lets an
//! `S<T>` be dropped when lifetimes inside T are over. VeriFast otherwise takes every lifetime in a fn's generic arguments to be alive
//! during the call. So for such an impl, either
//! - the marked type parameter is one through which `drop` cannot reach anything that dangles (see `compute_problem`); VeriFast then
//!   verifies `drop` without assuming that T's lifetimes are alive; or
//! - the impl is refused.
//!
//! What `drop` can reach is an allowlist: the code of this crate is followed, and everything that it uses must be of a known kind (see
//! `Reach`). Anything else is refused.
//!
//! The fns, closures and other destructors that such a `drop` can reach are verified without that assumption, too, for those of their type
//! parameters that can stand for a type that involves T, whoever else calls them (G255).

use rustc_hir::def_id::{CrateNum, DefId, LocalDefId};
use rustc_middle::mir;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::ty::{self, GenericArgKind, GenericArgsRef, Ty, TyCtxt};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

/// The names of the type parameters of `did` (a fn or closure, with those of its parents) whose lifetimes can be over when it runs, because
/// it is, or can be called by, a `drop` with `#[may_dangle]` parameters. To be called after `analyze`.
pub fn type_params(tcx: TyCtxt<'_>, did: DefId) -> Vec<String> {
    let generics = tcx.generics_of(did);
    REACHED.with(|r| match r.borrow().get(&did) {
        None => vec![],
        Some(params) => params.iter().map(|i| generics.param_at(*i as usize, tcx).name.to_string()).collect(),
    })
}

thread_local! {
    static PROBLEMS: RefCell<HashMap<DefId, String>> = RefCell::new(HashMap::new());
    static REACHED: RefCell<HashMap<DefId, BTreeSet<u32>>> = RefCell::new(HashMap::new());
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
    let all_marked: Vec<u32> = marked.iter().map(|p| p.index).collect();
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
        // 3. `drop` may drop a T, and T's destructor may use T's lifetimes. rustc's drop check rules out that these are over only if
        //    the type owns a T (a raw pointer to T does not count). If it does not (e.g. alloc's Weak), nothing that `drop` can
        //    reach may drop a T.
        let ty::Adt(def, args) = self_ty.kind() else {
            return Some(format!("`#[may_dangle] {name}`: unexpected self type"));
        };
        let owns_param = def
            .all_fields()
            .any(|f| owns(tcx, f.ty(tcx, args).skip_norm_wip(), param, &mut HashSet::new()));
        if !owns_param {
            if let Err(what) = Reach::check(tcx, drop_did, self_ty, vec![p.index], true) {
                return Some(format!(
                    "`#[may_dangle] {name}`: the type does not own a {name}, in a field or by a PhantomData<{name}>, so the compiler does not check that a {name} can still be dropped; but `drop`, or something it can call, {what}"
                ));
            }
        }
    }
    // 4. Whatever the type owns, `drop` may do nothing else with a T that could look inside it.
    Reach::check(tcx, drop_did, self_ty, all_marked, false)
        .err()
        .map(|what| format!("`#[may_dangle]`: not supported if `drop`, or something it can call, {what}"))
}

/// Fns and constants of core and alloc that neither drop a value of a type in their generic arguments nor look inside one, and that do not
/// call fns of a trait for such a type; by the path of their definition.
const HARMLESS: &[&str] = &[
    "core::ptr::non_null::NonNull::<T>::as_ptr",
    "core::ptr::non_null::NonNull::<T>::cast",
    "core::ptr::non_null::NonNull::<T>::as_ref",
    "core::ptr::non_null::NonNull::<T>::as_mut",
    "core::ptr::non_null::NonNull::<T>::addr",
    "core::ptr::non_null::NonNull::<T>::new_unchecked",
    "core::ptr::const_ptr::<impl *const T>::cast",
    "core::ptr::const_ptr::<impl *const T>::cast_mut",
    "core::ptr::const_ptr::<impl *const T>::addr",
    "core::ptr::const_ptr::<impl *const T>::is_null",
    "core::ptr::mut_ptr::<impl *mut T>::cast",
    "core::ptr::mut_ptr::<impl *mut T>::cast_const",
    "core::ptr::mut_ptr::<impl *mut T>::addr",
    "core::ptr::mut_ptr::<impl *mut T>::is_null",
    "core::ptr::addr_eq",
    "core::ptr::eq",
    "core::alloc::layout::Layout::for_value_raw",
    "core::alloc::layout::Layout::for_value",
    "core::alloc::layout::Layout::new",
    "core::mem::size_of",
    "core::mem::align_of",
    "core::mem::size_of_val",
    "core::mem::align_of_val",
    "core::mem::size_of_val_raw",
    "core::mem::align_of_val_raw",
    "core::mem::needs_drop",
    "core::mem::forget",
    "core::mem::SizedTypeProperties::IS_ZST",
    "core::mem::SizedTypeProperties::LAYOUT",
];

/// Fns of core and alloc that can drop values of a type in their generic arguments, or give them to the caller, but that do not look inside
/// them otherwise, and that do not call other fns of a trait for such a type. For a type that owns a T only.
const DROPPING: &[&str] = &["core::ptr::drop_in_place"];

/// The path of the definition of an item, not one through a reexport, which another crate can choose.
fn definition_path(tcx: TyCtxt<'_>, item: DefId) -> String {
    ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(tcx.def_path_str(item)))
}

/// Whether a crate is the real core, alloc or std: the one that defines certain items for the compiler, not any crate with that name.
fn is_std(tcx: TyCtxt<'_>, krate: CrateNum) -> bool {
    krate != rustc_hir::def_id::LOCAL_CRATE
        && [
            tcx.lang_items().sized_trait(),
            tcx.lang_items().owned_box(),
            tcx.get_diagnostic_item(rustc_span::sym::HashMap),
        ]
        .iter()
        .flatten()
        .any(|d| d.krate == krate)
}

/// Whether dropping a value of type `ty` might drop a value of a type that involves a marked parameter. When in doubt, yes. (The
/// destructors of types of this crate are followed separately.)
fn may_drop<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, marked: &Marked, seen: &mut HashSet<Ty<'tcx>>) -> bool {
    if !marked.involves(ty.into()) || !seen.insert(ty) {
        return false;
    }
    match ty.kind() {
        ty::RawPtr(..) | ty::Ref(..) | ty::FnDef(..) | ty::FnPtr(..) => false,
        ty::Adt(def, args) => {
            if def.is_manually_drop() || def.is_union() {
                return false;
            }
            // E.g. the PhantomData<T> in a Vec<T>: the container owns Ts.
            if def.is_phantom_data() {
                return may_drop(tcx, args.type_at(0), marked, seen);
            }
            if seen.len() > 1_000 {
                return true;
            }
            let foreign_destructor = def.destructor(tcx).is_some_and(|d| !d.did.is_local());
            (foreign_destructor && {
                let item_args = ty::GenericArgs::identity_for_item(tcx, def.did());
                let needed = tcx.destructor_constraints(*def);
                item_args.iter().zip(args.iter()).any(|(formal, actual)| needed.contains(&formal) && marked.involves(actual))
            }) || def.all_fields().any(|f| may_drop(tcx, f.ty(tcx, args).skip_norm_wip(), marked, seen))
        }
        ty::Tuple(tys) => tys.iter().any(|t| may_drop(tcx, t, marked, seen)),
        ty::Array(t, _) | ty::Slice(t) => may_drop(tcx, *t, marked, seen),
        _ => true,
    }
}

fn mentions<'tcx>(args: GenericArgsRef<'tcx>, param: Ty<'tcx>) -> bool {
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

/// The generic parameters of a fn that can stand for a type that involves a marked parameter, by index.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Marked(Vec<u32>);

impl Marked {
    fn involves<'tcx>(&self, arg: ty::GenericArg<'tcx>) -> bool {
        arg.walk().any(|x| match x.kind() {
            GenericArgKind::Type(t) => matches!(t.kind(), ty::Param(p) if self.0.contains(&p.index)),
            _ => false,
        })
    }
    fn any<'tcx>(&self, args: GenericArgsRef<'tcx>) -> bool {
        args.iter().any(|a| self.involves(a))
    }
    /// The marked parameters of an item that is used with `args`. (An item's parameters, its parent's first, are numbered as the
    /// arguments are.)
    fn of_callee<'tcx>(&self, args: GenericArgsRef<'tcx>) -> Marked {
        Marked(args.iter().enumerate().filter(|(_, a)| self.involves(*a)).map(|(i, _)| i as u32).collect())
    }
}

/// What a body uses: the types of its variables and constants, and the constants that are not values yet.
struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: Vec<Ty<'tcx>>,
    consts: Vec<(DefId, GenericArgsRef<'tcx>)>,
    /// The types of the places that are dropped, also when unwinding.
    dropped: Vec<Ty<'tcx>>,
    asm: bool,
    local_types: Vec<Ty<'tcx>>,
}

impl<'tcx> Uses<'tcx> {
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
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_const_operand(&mut self, c: &mir::ConstOperand<'tcx>, location: mir::Location) {
        self.types.push(c.const_.ty());
        match c.const_ {
            // (The bodies of promoted constants are visited with the fn's.)
            mir::Const::Unevaluated(u, _) if u.promoted.is_none() => self.consts.push((u.def, u.args)),
            _ => (),
        }
        self.super_const_operand(c, location);
    }
    fn visit_ty(&mut self, ty: Ty<'tcx>, _: mir::visit::TyContext) {
        self.types.push(ty);
    }
    fn visit_terminator(&mut self, terminator: &mir::Terminator<'tcx>, location: mir::Location) {
        match &terminator.kind {
            mir::TerminatorKind::Drop { place, .. } => {
                let ty = self.place_ty(place);
                self.types.push(ty);
                self.dropped.push(ty);
            }
            mir::TerminatorKind::InlineAsm { .. } => self.asm = true,
            _ => (),
        }
        self.super_terminator(terminator, location);
    }
}

/// Follows the code of this crate that `drop` can reach. Returns a problem if some of it uses anything other than
/// - types without fn pointers and trait objects, whose code cannot be followed and can look inside a T without mentioning it in its
///   type (e.g. an `unsafe fn(*mut u8)`), and without associated types that depend on T, which can select an impl for a particular T;
/// - constants that do not depend on T;
/// - fns and closures of this crate, which are followed, and destructors of this crate, for every type that is part of a type used;
/// - fns of traits, if the impl is known for every T; this excludes specialization. They then count as that impl's fn. A fn of a trait of
///   core, alloc or std for which the impl is not known can be used if it does not involve T: its contract is fixed, and passes no T;
/// - other fns of core, alloc and std, if they involve neither T nor a type of another crate, or are in one of the lists above.
///
/// If `must_not_drop`, it must not be able to drop a value that involves T either.
struct Reach<'tcx> {
    tcx: TyCtxt<'tcx>,
    must_not_drop: bool,
    todo: Vec<(LocalDefId, Marked)>,
}

impl<'tcx> Reach<'tcx> {
    fn check(tcx: TyCtxt<'tcx>, drop_did: DefId, self_ty: Ty<'tcx>, marked: Vec<u32>, must_not_drop: bool) -> Result<(), String> {
        let marked = Marked(marked);
        let mut reach = Reach { tcx, must_not_drop, todo: vec![] };
        reach.check_types(drop_did, vec![self_ty], &marked)?;
        reach.todo.push((drop_did.expect_local(), marked));
        let mut seen: HashSet<(LocalDefId, Marked)> = HashSet::new();
        while let Some((did, marked)) = reach.todo.pop() {
            if seen.insert((did, marked.clone())) {
                REACHED.with(|r| r.borrow_mut().entry(did.to_def_id()).or_default().extend(reach.type_params_among(did, &marked)));
                // Recursion with ever larger types has finitely many sets of marked parameters.
                reach.check_body(did, &marked)?;
            }
        }
        Ok(())
    }

    /// The marked parameters of `did` that are type parameters it declares or inherits. (A closure's arguments also include its signature and
    /// the types of what it captures, after those of its parents.)
    fn type_params_among(&self, did: LocalDefId, marked: &Marked) -> Vec<u32> {
        let generics = self.tcx.generics_of(self.tcx.typeck_root_def_id(did.to_def_id()));
        marked.0.iter().copied().filter(|i| (*i as usize) < generics.count()).collect()
    }

    fn check_body(&mut self, did: LocalDefId, marked: &Marked) -> Result<(), String> {
        let tcx = self.tcx;
        if !tcx.is_mir_available(did.to_def_id()) {
            return Err(format!("calls `{}`, whose code is not known", tcx.def_path_str(did)));
        }
        let mut uses = Uses { tcx, types: vec![], consts: vec![], dropped: vec![], asm: false, local_types: vec![] };
        let body = tcx.mir_drops_elaborated_and_const_checked(did);
        if body.is_stolen() {
            // E.g. a const fn that the compiler has already evaluated.
            uses.visit(tcx.optimized_mir(did));
        } else {
            uses.visit(&body.borrow());
        }
        for promoted in tcx.promoted_mir(did).iter() {
            uses.visit(promoted);
        }
        if uses.asm {
            return Err("uses inline assembly".to_string());
        }
        if self.must_not_drop {
            if let Some(ty) = uses.dropped.iter().find(|ty| may_drop(tcx, **ty, marked, &mut HashSet::new())) {
                return Err(format!("can drop a `{ty}`"));
            }
        }
        for (item, args) in uses.consts {
            if marked.any(args) && !self.is_listed(HARMLESS, item) {
                return Err(format!("uses the constant `{}`, which can depend on the type", definition_path(tcx, item)));
            }
        }
        self.check_types(did.to_def_id(), uses.types, marked)
    }

    /// Checks the types that a value of one of the types `todo`, which are used in `body`, is made of or points to: the types in it and, for
    /// each struct, enum and union among them, the types of its fields, and so on. Not those inside a PhantomData, which has no value.
    fn check_types(&mut self, body: DefId, mut todo: Vec<Ty<'tcx>>, marked: &Marked) -> Result<(), String> {
        let tcx = self.tcx;
        let mut seen = HashSet::new();
        while let Some(ty) = todo.pop() {
            if !seen.insert(ty) {
                continue;
            }
            // A type that grows as it is unfolded (`struct A<T>(Option<Box<A<(T, T)>>>)`) would never end.
            if seen.len() > 20_000 {
                return Err("uses too many types".to_string());
            }
            match ty.kind() {
                ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never | ty::Param(_) => (),
                ty::Array(t, _) | ty::Slice(t) | ty::Pat(t, _) | ty::RawPtr(t, _) | ty::Ref(_, t, _) => todo.push(*t),
                ty::Tuple(ts) => todo.extend(ts.iter()),
                ty::Adt(def, _) if def.is_phantom_data() => (),
                // The message of a panic. It can hold only what the code that makes it uses.
                ty::Adt(def, _) if tcx.lang_items().format_arguments() == Some(def.did()) => (),
                ty::Adt(def, args) => {
                    if let Some(d) = def.destructor(tcx) {
                        if let Some(d) = d.did.as_local() {
                            let impl_marked = self.destructor_params(d, args, marked)?;
                            self.todo.push((d, impl_marked));
                        } else if !is_std(tcx, d.did.krate) {
                            return Err(format!("uses a `{ty}`, which has a destructor in another crate"));
                        }
                    }
                    todo.extend(args.types());
                    todo.extend(def.all_fields().map(|field| field.ty(tcx, args).skip_norm_wip()));
                }
                // (A closure's other arguments include its signature as a fn pointer type.)
                ty::Closure(did, args) => {
                    self.check_fn(body, *did, args, marked)?;
                    todo.push(args.as_closure().tupled_upvars_ty());
                    todo.extend(args.as_closure().parent_args().iter().filter_map(|a| a.as_type()));
                }
                ty::FnDef(did, args) => {
                    let args = args.skip_binder();
                    self.check_fn(body, *did, args, marked)?;
                    todo.extend(args.types());
                }
                // The metadata of a pointer to T: its length or vtable.
                ty::Alias(_, ty::AliasTy { kind: ty::AliasTyKind::Projection { def_id }, .. })
                    if tcx.lang_items().metadata_type() == Some(*def_id) => {}
                ty::Alias(_, alias) if !marked.any(alias.args) => (),
                ty::FnPtr(..) | ty::Dynamic(..) => {
                    return Err(format!("uses a function pointer or a trait object, here `{ty}`: it can look inside a value that can dangle, or drop it"))
                }
                _ => return Err(format!("uses the type `{ty}`, which VeriFast cannot follow here")),
            }
        }
        Ok(())
    }

    /// The marked parameters of the Drop impl of a type with arguments `args`. They are the arguments of its self type in some order.
    fn destructor_params(&self, drop_did: LocalDefId, args: GenericArgsRef<'tcx>, marked: &Marked) -> Result<Marked, String> {
        let impl_self_ty = self.tcx.type_of(self.tcx.parent(drop_did.to_def_id())).skip_binder();
        let ty::Adt(_, impl_args) = impl_self_ty.kind() else {
            return Err(format!("uses the destructor of `{impl_self_ty}`"));
        };
        let mut params = vec![];
        for (formal, _) in impl_args.iter().zip(args.iter()).filter(|(_, actual)| marked.involves(*actual)) {
            match formal.as_type().map(|t| t.kind()) {
                Some(ty::Param(p)) => params.push(p.index),
                _ => return Err(format!("uses the destructor of `{impl_self_ty}`")),
            }
        }
        params.sort();
        Ok(Marked(params))
    }

    fn is_listed(&self, list: &[&str], item: DefId) -> bool {
        is_std(self.tcx, item.krate) && list.contains(&definition_path(self.tcx, item).as_str())
    }

    /// Checks the use in `body` of a fn or closure, which might be called.
    fn check_fn(&mut self, body: DefId, item: DefId, args: GenericArgsRef<'tcx>, marked: &Marked) -> Result<(), String> {
        let tcx = self.tcx;
        if tcx.is_constructor(item) {
            return Ok(());
        }
        let Some(trait_did) = tcx.trait_of_assoc(item) else { return self.check_known_fn(item, args, marked) };
        let name = definition_path(tcx, item);
        let typing_env = ty::TypingEnv::post_analysis(tcx, body);
        let instance = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(args))
            .ok()
            .and_then(|args| ty::Instance::try_resolve(tcx, typing_env, item, args).ok().flatten());
        match instance {
            Some(ty::Instance { def: ty::InstanceKind::Item(did), args }) => self.check_known_fn(did, args, marked),
            // A call of a closure, which is followed where its type is checked.
            Some(ty::Instance { def: ty::InstanceKind::Shim(ty::ShimKind::ClosureOnce { .. }), .. }) => Ok(()),
            Some(_) => Err(format!("calls `{name}` for a built-in impl")),
            None if marked.any(args) => {
                Err(format!("calls `{name}`, for which the impl depends on the type and can be one that looks inside it"))
            }
            // E.g. `A::deallocate` for a parameter `A: Allocator` that is not marked.
            None if is_std(tcx, trait_did.krate) => Ok(()),
            None => Err(format!("calls `{name}`, for which the impl is not known")),
        }
    }

    /// Checks the use of a fn that is not a trait fn, or a trait fn's default body, or the fn of an impl.
    fn check_known_fn(&mut self, item: DefId, args: GenericArgsRef<'tcx>, marked: &Marked) -> Result<(), String> {
        let tcx = self.tcx;
        if let Some(did) = item.as_local() {
            self.todo.push((did, marked.of_callee(args)));
            return Ok(());
        }
        let name = definition_path(tcx, item);
        if !is_std(tcx, item.krate) {
            return Err(format!("calls `{name}`, a fn of another crate"));
        }
        if self.is_listed(HARMLESS, item) {
            return Ok(());
        }
        if self.is_listed(DROPPING, item) && (!self.must_not_drop || !marked.any(args)) {
            return Ok(());
        }
        if marked.any(args) {
            return Err(format!("calls `{name}`, which might look inside a value that can dangle, or drop it"));
        }
        // It might call fns of a trait for such a type.
        let other_type = args.iter().flat_map(|a| a.walk()).find_map(|a| match a.kind() {
            GenericArgKind::Type(t) => matches!(t.kind(), ty::Adt(def, _) if !is_std(tcx, def.did().krate)).then_some(t),
            _ => None,
        });
        match other_type {
            Some(t) => Err(format!("calls `{name}` with the type `{t}`, whose impls cannot be followed")),
            None => Ok(()),
        }
    }
}
