// SOUNDNESS (G284), must fail. A generic impl for UnsafeCell<T>: Self would be read as T, so the bound T: Sync would prove that
// UnsafeCell<T> is Sync. The impl is refused even though its self type has a type parameter.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl<T: Sync> Need for UnsafeCell<T> {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

fn main() {}
