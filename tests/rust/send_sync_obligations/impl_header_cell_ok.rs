// SOUNDNESS (G284): what is not refused by the check on impl headers (see impl_header_cell_*.rs). An UnsafeCell in a field of the self
// type is not in the impl's header: the self type is a type of its own, and VeriFast does not take it to be Sync. A generic impl is checked
// for a type parameter, of which nothing is known. Impls without fns, and impls of traits whose fns have no contract, are not checked.
#![allow(dead_code)]
use std::cell::{Cell, UnsafeCell};

pub struct My<T> { pub x: T }
pub struct S { c: UnsafeCell<u8> }
pub struct Z {}

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

pub trait Need2<T> {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(T)) == true;
}

pub trait Zero {
    unsafe fn z() -> u8;
    //@ req true;
    //@ ens result == 0;
}

// A cell in a field: honest impls are checked as before.
impl Zero for S {
    unsafe fn z() -> u8
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

// A cell in a field: S is not taken to be Sync.
impl Need for S {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true; //~should_fail
    {}
}

// Cell<u8> (std's, with an UnsafeCell in its field) is not taken to be Sync.
impl Need for Cell<u8> {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true; //~should_fail
    {}
}

// A generic impl: nothing is known of T.
impl<T> Need2<T> for Z {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(T)) == true; //~should_fail
    {}
}

impl<T> Zero for My<T> {
    unsafe fn z() -> u8
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

// No fns: not checked against any contract.
pub trait Mk { type Out; }
pub struct X {}
impl Mk for X { type Out = UnsafeCell<u8>; }
pub trait Marker {}
impl Marker for My<UnsafeCell<u8>> {}

// The generic impl's fn, called with T an associated type that stands for an UnsafeCell, still says nothing about it.
unsafe fn use_zero<M: Mk>() -> u8
//@ req true;
//@ ens result == 0;
{
    <My<M::Out> as Zero>::z()
}

fn top()
//@ req true;
//@ ens true;
{
    unsafe {
        let r = use_zero::<X>();
        let s = <S as Zero>::z();
        assert!(r == s);
    }
}

fn main() {}
