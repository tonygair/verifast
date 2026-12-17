// verifast_options{ignore_unwind_paths skip_specless_fns}

// As trait_impl_routing.rs, for a trait with a type parameter. Given `impl<P: Marker> G<P> for S`, a crate that depends on
// this one can have `struct Loc; impl G<Loc> for S`, as Loc does not implement Marker. So if the trait has a type parameter,
// an impl with a where-clause is not taken to be the only one that can apply, and the call is not routed to it. (That is
// more than needed for the trait argument `*const P` used here, which the orphan rule rejects in another crate.) The impl
// for U has no where-clauses: coherence rejects any other.

pub trait Marker {}

pub struct S { pub v: u8 }
impl<P: Marker> From<*const P> for S {
    fn from(p: *const P) -> S
    //@ req true;
    //@ ens result.v == 1;
    //@ safety_proof { let r = call(); close u8_own(_t, r.v); close <S>.own(_t, r); }
    { S { v: 1 } }
}
pub unsafe fn bounded<P>(p: *const P) -> S where S: From<*const P>
//@ req true;
//@ ens result.v == 1;
{
    <S as From<*const P>>::from(p) //~should_fail
}

pub struct U { pub v: u8 }
impl<P> From<*const P> for U {
    fn from(p: *const P) -> U
    //@ req true;
    //@ ens result.v == 1;
    //@ safety_proof { let r = call(); close u8_own(_t, r.v); close <U>.own(_t, r); }
    { U { v: 1 } }
}
pub unsafe fn unbounded<P>(p: *const P) -> U
//@ req true;
//@ ens result.v == 1;
{
    <U as From<*const P>>::from(p)
}

fn main() {}
