// SOUNDNESS (G284): what the refusal of `Self` and of type aliases with an UnsafeCell (self_cell_*.rs, alias_cell*.rs) leaves alone. `Self` of
// an impl whose self type has no UnsafeCell in it as written: a generic impl (checked for an abstract parameter), a cell-free instance, a struct
// with a cell field (a type of its own, which VeriFast does not take to be Sync), Cell<u8>. Aliases without a cell, generic or not.
#![allow(dead_code)]
use std::cell::{Cell, UnsafeCell};

pub struct W<T> { pub x: T }
pub struct S { c: UnsafeCell<u8> }

pub type A = W<u8>;
pub type C<T> = W<T>;
pub type D = W<Cell<u8>>;

impl<T> W<T> {
    pub unsafe fn same(p: *mut Self) -> *mut Self
    //@ req [?f](*p |-> ?v);
    //@ ens [f](*result |-> v) &*& result == p;
    {
        //@ assert [f](*(p as *Self) |-> v);
        p
    }
}

impl W<u8> {
    pub unsafe fn sync_fact()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

impl S {
    pub unsafe fn not_sync()
    //@ req is_Sync(typeid(Self)) == true;
    //@ ens false;
    {}
}

impl W<Cell<u8>> {
    pub unsafe fn same_cell(p: *mut Self) -> *mut Self
    //@ req [?f](*p |-> ?v);
    //@ ens [f](*result |-> v) &*& result == (p as *Self);
    { p }
}

/*@
lem alias_facts()
    req true;
    ens is_Sync(typeid(A)) == true &*& is_Sync(typeid(C<u16>)) == true;
{
}

lem alias_cell_free(p: *D)
    req true;
    ens pointer_within_limits(p) == pointer_within_limits(p);
{
}
@*/

fn main() {}
