//! Fn pointer types as VeriFast sees them (G266, G313, G357).
//!
//! VeriFast's typeid of a fn pointer type is made from its header (safety, ABI, whether it is variadic), its output type and its input
//! types. A lifetime that the type itself binds, as in `for<'x> fn(&'x u8)`, has no name outside the type. It is exported as a number:
//! which binder it belongs to, counted from the lifetime outwards, and which of that binder's lifetimes it is. So the number does not
//! depend on what the type is a part of: `fn(T)`, with `for<'x> fn(&'x u8)` for T, is the same as `fn(for<'x> fn(&'x u8))`.
//!
//! The numbers are not enough. VeriFast infers lifetimes that are erased in MIR, and its prover knows nothing about the scope of a bound
//! lifetime. So `for<'x> fn(&'x u8, &'a u8)` and `for<'x> fn(&'a u8, &'x u8)` would become one type if 'a were taken to be 'x, and
//! `fn(T)` would become `for<'x> fn(&'x u8)`. Therefore the places where the type's own lifetimes occur are exported too. Such a place is
//! a path in the type, so it stays the same if type parameters and free lifetimes are replaced by others.
//!
//! A lifetime that is bound outside the type, as in the where-clause `for<'x> F: Tr<fn(&'x u8)>`, is exported like in other types.
//!
//! The lifetimes of a binder are numbered in the order in which they occur in the type. Otherwise `for<'a, 'b> fn(&'a u8, &'b u8)` and
//! `for<'a, 'b> fn(&'b u8, &'a u8)`, which are the same type for rustc's trait system, would be two types for VeriFast.

use rustc_middle::ty::{self, Ty, TyCtxt, TypeFoldable, TypeFolder, TypeSuperFoldable};

/// The first region variable that stands for a bound lifetime. (MIR bodies have no region variables at this point. Those from
/// trait_args::FIRST_TIED to this one stand for tied lifetimes.)
pub const FIRST_BOUND: u32 = 0x2000_0000;

const MAX_PER_BINDER: u32 = 0x1_0000;
const MAX_BINDERS: u32 = 0x1000;

/// The name under which a region variable is exported, if it stands for a bound lifetime.
pub fn bound_lifetime_name(vid: ty::RegionVid) -> Option<String> {
    let n = vid.as_u32();
    (FIRST_BOUND..crate::clause_lifetimes::FIRST_IN_CLAUSE).contains(&n).then(|| format!("'<bound{}>", n - FIRST_BOUND))
}

/// Numbers the lifetimes of the outermost binder. Those of the binders inside it are numbered when the types there are exported.
struct BoundNumberer<'tcx> {
    tcx: TyCtxt<'tcx>,
    binders: u32,    // the number of binders around the current position, without the outermost one
    path: Vec<u32>,  // for each type or const around the current position, how many of its parts have been visited
    places: String,  // the path and the number of each lifetime of the outermost binder
}

impl<'tcx> BoundNumberer<'tcx> {
    fn next_part(&mut self) {
        *self.path.last_mut().unwrap() += 1;
    }

    fn inside<R>(&mut self, fold: impl FnOnce(&mut Self) -> R) -> R {
        self.next_part();
        self.path.push(0);
        let result = fold(self);
        self.path.pop();
        result
    }
}

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for BoundNumberer<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_binder<T: TypeFoldable<TyCtxt<'tcx>>>(&mut self, binder: ty::Binder<'tcx, T>) -> ty::Binder<'tcx, T> {
        self.binders += 1;
        let binder = binder.super_fold_with(self);
        self.binders -= 1;
        binder
    }

    fn fold_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.inside(|this| ty.super_fold_with(this))
    }

    fn fold_const(&mut self, ct: ty::Const<'tcx>) -> ty::Const<'tcx> {
        self.inside(|this| ct.super_fold_with(this))
    }

    fn fold_region(&mut self, region: ty::Region<'tcx>) -> ty::Region<'tcx> {
        self.next_part();
        match region.kind() {
            ty::RegionKind::ReBound(ty::BoundVarIndexKind::Bound(index), bound_region) if index.as_u32() == self.binders => {
                let (d, v) = (index.as_u32(), bound_region.var.as_u32());
                assert!(d < MAX_BINDERS && v < MAX_PER_BINDER, "Too many bound lifetimes in a fn pointer type");
                let path: Vec<String> = self.path.iter().map(|part| part.to_string()).collect();
                self.places.push_str(&format!(" {}:{}", path.join("."), v));
                ty::Region::new_var(self.tcx, ty::RegionVid::from_u32(FIRST_BOUND + d * MAX_PER_BINDER + v))
            }
            _ => region,
        }
    }
}

/// The output type and then the input types of a fn pointer type, with its own lifetimes as region variables (see
/// bound_lifetime_name), and the places where these lifetimes occur.
pub fn signature<'tcx>(tcx: TyCtxt<'tcx>, sig: ty::Binder<'tcx, ty::FnSigTys<TyCtxt<'tcx>>>) -> (Vec<Ty<'tcx>>, String) {
    let sig = tcx.anonymize_bound_vars(sig).skip_binder();
    let mut numberer = BoundNumberer { tcx, binders: 0, path: vec![0], places: String::new() };
    let tys = std::iter::once(sig.output()).chain(sig.inputs().iter().copied()).map(|ty| ty.fold_with(&mut numberer)).collect();
    (tys, numberer.places)
}
