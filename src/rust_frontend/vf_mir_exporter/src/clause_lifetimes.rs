//! The lifetimes that a where-clause binds itself, as in `for<'a> F: Tr<&'a u8>`.
//!
//! SOUNDNESS (G415): they are exported under names that cannot be written in Rust. With their own names, the clause in
//! `fn f<'__18, F: FnOnce(&u8, &'__18 u8)>` or in a `macro` item could mention another lifetime of the same name, which VeriFast then also
//! took for a bound one. So it used the clause for lifetimes for which it does not hold.

use rustc_middle::ty::{self, TyCtxt};

/// The first region variable that stands for a clause's own lifetime. (Those below it are in use in fn_ptrs.rs and trait_args.rs.)
pub const FIRST_IN_CLAUSE: u32 = 0x3000_0000;

fn name(n: u32) -> String {
    format!("'<clause{}>", n)
}

/// The name under which a region variable is exported, if it stands for a clause's own lifetime.
pub fn clause_lifetime_name(vid: ty::RegionVid) -> Option<String> {
    vid.as_u32().checked_sub(FIRST_IN_CLAUSE).map(name)
}

/// The clause, with its own lifetimes as region variables, and the names of these lifetimes.
pub fn open_clause<'tcx>(tcx: TyCtxt<'tcx>, clause: ty::Clause<'tcx>) -> (ty::ClauseKind<'tcx>, Vec<String>) {
    let kind = clause.kind();
    let names = kind
        .bound_vars()
        .iter()
        .enumerate()
        .map(|(i, v)| match v {
            ty::BoundVariableKind::Region(_) => name(i as u32),
            _ => todo!(),
        })
        .collect();
    let opened = tcx.instantiate_bound_regions(kind, |region| {
        ty::Region::new_var(tcx, ty::RegionVid::from_u32(FIRST_IN_CLAUSE + region.var.as_u32()))
    });
    (opened.0, names)
}
