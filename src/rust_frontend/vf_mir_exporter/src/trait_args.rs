//! The real generic arguments of a call through a trait (G242).
//!
//! MIR erases the lifetimes in a call's generic arguments. A fn that is verified for every lifetime may be given any lifetime in
//! ghost code, but a trait fn is not such a fn: the impl that runs at a call of `<T as Tr<'b>>::f` is checked against the trait fn's
//! contract for the real `'b` only. So for a trait fn, this module finds out, for each lifetime in the arguments of the trait (`Self`
//! included, and also inside types, as in `T: Tr<&'b u8>`), either
//! - which lifetime it is; or
//! - that the trait is implemented for every choice of it, so that ghost code may choose it. It is then left erased; or
//! - that this is so if the same lifetime is chosen for some others, too, as in `impl<'a> Tr<'a> for S<'a>`. These are then "tied": they
//!   are the same region variable.
//! If it can do none of these, the arguments are unknown, and VeriFast must not use the trait fn's contract for the call.

use rustc_hir::def_id::DefId;
use rustc_middle::traits::{BuiltinImplSource, ImplSource};
use rustc_middle::ty::{self, GenericArgsRef, TyCtxt, TypeFoldable, TypeSuperVisitable, TypeVisitable, TypeVisitor};
use std::collections::HashMap;

/// The first region variable that stands for tied lifetimes. (MIR bodies have no region variables at this point.)
pub const FIRST_TIED: u32 = 0x1000_0000;

/// The name under which a region variable is exported, if it stands for tied lifetimes.
pub fn tied_lifetime_name(vid: ty::RegionVid) -> Option<String> {
    let n = vid.as_u32();
    (n >= FIRST_TIED).then(|| format!("'<tied{}>", n - FIRST_TIED))
}

/// Returns `args`, the generic arguments of the fn `def_id` in a body, with what is known about the lifetimes of the trait's arguments
/// filled in, or None if `def_id` is a trait fn and they are unknown.
pub fn real_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    def_id: DefId,
    args: GenericArgsRef<'tcx>,
) -> Option<GenericArgsRef<'tcx>> {
    let Some(trait_did) = tcx.trait_of_assoc(def_id) else { return Some(args) };
    let n = tcx.generics_of(trait_did).count();
    let trait_args = tcx.mk_args(&args[..n]);
    if free_regions(tcx, trait_args).is_empty() && !Shape::of(trait_args).nested_binder {
        return Some(args);
    }
    let mut next = FIRST_TIED;
    let trait_args = real_trait_args(tcx, typing_env, trait_did, trait_args, &mut next, 0)?;
    let trait_args = erase_untied(tcx, trait_args);
    Some(tcx.mk_args_from_iter(trait_args.iter().chain(args.iter().skip(n))))
}

/// Erases each variable that occurs once in `value`: it is not tied to anything.
pub fn erase_untied<'tcx, T: TypeFoldable<TyCtxt<'tcx>> + Copy>(tcx: TyCtxt<'tcx>, value: T) -> T {
    let mut counts: HashMap<ty::Region<'tcx>, usize> = HashMap::new();
    for r in free_regions(tcx, value) {
        *counts.entry(r).or_default() += 1;
    }
    ty::fold_regions(tcx, value, |r, _| {
        if r.is_var() && counts.get(&r) == Some(&1) { tcx.lifetimes.re_erased } else { r }
    })
}

/// Each lifetime in the result is either a real one or a variable. The trait is implemented for every choice of the variables.
fn real_trait_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    trait_did: DefId,
    args: GenericArgsRef<'tcx>,
    next: &mut u32,
    depth: usize,
) -> Option<GenericArgsRef<'tcx>> {
    if depth > 16 {
        return None;
    }
    let mut fresh = || {
        *next += 1;
        ty::Region::new_var(tcx, ty::RegionVid::from_u32(*next - 1))
    };
    let args = tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(args)).ok()?;
    let trait_ref = ty::TraitRef::new_from_args(tcx, trait_did, args);
    match tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref)).ok()? {
        ImplSource::Param(_) => {
            // A where-clause (or a bound of an associated type, which is not supported). rustc has used the only one that matches.
            let mut found: Option<ty::PolyTraitRef<'tcx>> = None;
            for clause in typing_env.param_env.caller_bounds() {
                let Some(clause) = clause.as_trait_clause() else { continue };
                if clause.def_id() != trait_did {
                    continue;
                }
                let clause = clause.map_bound(|c| c.trait_ref);
                let erased = tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(clause));
                if erased.args != args || found == Some(clause) {
                    continue;
                }
                if found.is_some() {
                    return None;
                }
                found = Some(clause);
            }
            // `T: for<'x> Tr<'x>` holds for every 'x.
            Some(tcx.instantiate_bound_regions(found?, |_| fresh()).0.args)
        }
        ImplSource::UserDefined(data) => {
            let impl_did = data.impl_def_id;
            let header = tcx.impl_trait_ref(impl_did);
            let shape = Shape::of(header.skip_binder().args);
            // An alias may depend on lifetimes in other ways than by containing them, and two impls may differ in the binders of fn
            // pointer types only.
            if shape.alias || shape.nested_binder {
                return None;
            }
            // Any choice of the lifetimes in the impl's own arguments gives an instance of the impl, if its where-clauses hold.
            let impl_args = ty::fold_regions(tcx, data.args,|_, _| fresh());
            for (clause, _) in tcx.clauses_of(impl_did).instantiate(tcx, impl_args) {
                let clause = clause.skip_norm_wip();
                if !free_regions(tcx, clause).iter().any(|r| r.is_var()) {
                    continue;
                }
                let clause = clause.as_trait_clause()?.no_bound_vars()?;
                if is_sized_trait(tcx, clause.def_id()) {
                    continue;
                }
                // Whatever the where-clause requires of these lifetimes must hold for every choice.
                let clause_args = clause.trait_ref.args;
                if Shape::of(clause_args).alias {
                    return None;
                }
                let required = real_trait_args(tcx, typing_env, clause.def_id(), clause_args, next, depth + 1)?;
                let (required, given) = (free_regions(tcx, required), free_regions(tcx, clause_args));
                if required.len() != given.len() {
                    return None;
                }
                let mut choice = HashMap::new();
                for (r, g) in required.into_iter().zip(given) {
                    if if r.is_var() { *choice.entry(r).or_insert(g) != g } else { r != g } {
                        return None;
                    }
                }
            }
            // A 'static in the header is the real lifetime.
            Some(header.instantiate(tcx, impl_args).skip_norm_wip().args)
        }
        ImplSource::Builtin(BuiltinImplSource::Trivial | BuiltinImplSource::Misc, _) => {
            // `&T` and `*const T` are Copy and Clone, whatever T is.
            let is_copy_or_clone =
                tcx.lang_items().copy_trait() == Some(trait_did) || tcx.lang_items().clone_trait() == Some(trait_did);
            let is_pointer = matches!(args.type_at(0).kind(), ty::Ref(_, _, ty::Mutability::Not) | ty::RawPtr(..));
            (is_copy_or_clone && is_pointer).then(|| ty::fold_regions(tcx, args,|_, _| fresh()))
        }
        ImplSource::Builtin(..) => None,
    }
}

fn is_sized_trait(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let items = tcx.lang_items();
    [items.sized_trait(), items.meta_sized_trait(), items.pointee_sized_trait()].contains(&Some(did))
}

/// The lifetimes in `value` that are not bound inside it, in order, erased ones included.
fn free_regions<'tcx, T: TypeFoldable<TyCtxt<'tcx>>>(tcx: TyCtxt<'tcx>, value: T) -> Vec<ty::Region<'tcx>> {
    let mut regions = Vec::new();
    ty::fold_regions(tcx, value,|r, _| {
        regions.push(r);
        r
    });
    regions
}

#[derive(Default)]
struct Shape {
    /// Whether there is an alias, such as an associated type
    alias: bool,
    /// Whether there is a type with a binder of its own (a fn pointer or a trait object)
    nested_binder: bool,
}

impl Shape {
    fn of<'tcx>(args: GenericArgsRef<'tcx>) -> Shape {
        let mut shape = Shape::default();
        args.visit_with(&mut shape);
        shape
    }
}

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Shape {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
        match ty.kind() {
            ty::Alias(..) => self.alias = true,
            ty::FnPtr(..) | ty::Dynamic(..) | ty::UnsafeBinder(..) => self.nested_binder = true,
            _ => {}
        }
        ty.super_visit_with(self)
    }
}
