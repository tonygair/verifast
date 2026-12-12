// SHOULD FAIL. Position: `Self` of an impl for ManuallyDrop<u8> is not u8.
#![allow(dead_code)]
use std::mem::ManuallyDrop;

pub struct W<T> { pub x: T }

impl W<ManuallyDrop<u8>> {
    pub unsafe fn f()
    //@ req true;
    //@ ens typeid(Self) == typeid(W<u8>);
    {}
}

fn main() {}
