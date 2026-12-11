// SHOULD FAIL. Position: trait impl header for W<UnsafeCell<u8>>. As s34, with the cell as a generic argument of the self type.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl Need for W<UnsafeCell<u8>> {
    unsafe fn n()
    //@ req true;
    //@ ens true;
    {}
}

fn main() {}
