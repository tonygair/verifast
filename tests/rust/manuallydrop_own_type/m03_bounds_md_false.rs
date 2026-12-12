// SHOULD FAIL. Source: G266 p17 (design-g266/p17_neq_cell.rs) with ManuallyDrop<u8> in the place of UnsafeCell<u8>. Position: an
// unsafe trait whose impl proves typeid(A) != typeid(B) from clashing bounds; if ManuallyDrop<u8> and u8 had one typeid, the caller
// would get `false` and a wild write would verify.
#![crate_type = "lib"]
#![allow(unused)]
use std::mem::ManuallyDrop;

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

pub fn boom<K: Neq<ManuallyDrop<u8>, u8>>() {
    unsafe {
        K::neq();
        //@ assert false;
        *(8 as *mut u8) = 1;
    }
}
