// verifast_options{ignore_unwind_paths}
#![feature(slice_index_methods)]
// Calls to a crate's own GENERIC trait impl are routed by rustc's call-site resolution (resolvedLocalImplItem, Ch10
// `String[idx..]`). A second impl of the same trait for the same type must not lend its spec to the other's calls.
use std::ops::Index;
use std::slice::SliceIndex;

pub struct S { p: &'static str }

pub struct Marker;

impl<I> Index<I> for S where I: SliceIndex<str> {
    type Output = I::Output;
    fn index(&self, index: I) -> &I::Output
    //@ req [?q](*self).p |-> ?p;
    /*@
    ens [q](*self).p |-> p &*&
        if typeid(I) == typeid(std::ops::RangeFrom<usize>) { result as *u8 == p as *u8 + 1 } else { true };
    @*/
    //@ safety_proof { assume(false); }
    //@ assume_correct
    {
        index.index(self.p)
    }
}

impl Index<Marker> for S {
    type Output = str;
    fn index(&self, index: Marker) -> &str
    //@ req [?q](*self).p |-> ?p;
    //@ ens [q](*self).p |-> p &*& result as *u8 == p as *u8 + 7;
    //@ safety_proof { assume(false); }
    //@ assume_correct
    {
        self.p
    }
}

unsafe fn routed(s: &S)
//@ req [?q](*s).p |-> ?p &*& [_]frac_borrow(?k, ref_initialized_(s)) &*& [?g]lifetime_token(k);
//@ ens [q](*s).p |-> p &*& [g]lifetime_token(k);
{
    let r = &s[1..];
    //@ assert r as *u8 == p as *u8 + 1;
    // A call like this leaves an extra [g]lifetime_token(k) on some path, routed or not (the same with a non-generic impl;
    // recorded separately, not part of this test). So end the path with an expected failure once the routing is checked.
    //@ assert false; //~should_fail
}

unsafe fn routed_no_more(s: &S)
//@ req [?q](*s).p |-> ?p &*& [_]frac_borrow(?k, ref_initialized_(s)) &*& [?g]lifetime_token(k);
//@ ens [q](*s).p |-> p &*& [g]lifetime_token(k);
{
    let r = &s[1..];
    //@ assert r as *u8 == p as *u8 + 2; //~should_fail
}

unsafe fn other_impl_not_used(s: &S)
//@ req [?q](*s).p |-> ?p &*& [_]frac_borrow(?k, ref_initialized_(s)) &*& [?g]lifetime_token(k);
//@ ens [q](*s).p |-> p &*& [g]lifetime_token(k);
{
    let r = &s[1..];
    //@ assert r as *u8 == p as *u8 + 7; //~should_fail
}

fn main() {}
