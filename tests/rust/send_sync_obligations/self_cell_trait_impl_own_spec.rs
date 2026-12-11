// SOUNDNESS (G284), must fail. A trait whose fn has no contract (so the check on impl headers does not apply), and an impl fn with a
// contract of its own that names `Self`, for a self type with an UnsafeCell.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

pub trait Tr { unsafe fn f(); }

impl Tr for W<UnsafeCell<u8>> {
    unsafe fn f()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

fn main() {}
