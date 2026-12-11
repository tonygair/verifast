// SHOULD FAIL. Position: trait impl header for the bare cell. The trait promises is_Sync(Self); the impl fn promises nothing, which only
// meets the trait's contract if Self (UnsafeCell<u8>) is read as u8.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl Need for UnsafeCell<u8> {
    unsafe fn n()
    //@ req true;
    //@ ens true;
    {}
}

fn main() {}
