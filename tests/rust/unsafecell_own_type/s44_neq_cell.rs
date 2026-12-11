// SHOULD FAIL. Source: G266 design-g266/p17_neq_cell.rs. Position: typeid inequality of the pair as a trait's promise.
// Neq<UnsafeCell<u8>, u8> promises typeid(A) != typeid(B); with the pair merged that is false, and a safe fn reaches `assert false`.
#![crate_type = "lib"]
#![allow(unused)]
use std::cell::UnsafeCell;

pub trait Tr<A> { type Out; }

pub unsafe trait Neq<A, B>: Sized {
    unsafe fn neq();
    //@ req true;
    //@ ens typeid(A) != typeid(B);
    //@ on_unwind_ens false;
}

pub struct W<F> { f: F }

unsafe impl<F: Tr<A, Out = u8> + Tr<B, Out = u16>, A, B> Neq<A, B> for W<F> {
    unsafe fn neq()
    //@ req true;
    //@ ens typeid(A) != typeid(B);
    //@ on_unwind_ens false;
    {
        //@ if typeid(A) == typeid(B) { assert typeid(<F as Tr<A>>::Out) == typeid(<F as Tr<B>>::Out); assert false; }
    }
}

pub fn boom<K: Neq<UnsafeCell<u8>, u8>>() {
    unsafe {
        K::neq();
        //@ assert false;
        *(8 as *mut u8) = 1;
    }
}
