// SOUNDNESS (G284), must fail. The UnsafeCell is deep in a trait argument (a tuple in a reference in an array), in the second trait
// argument. &(u8, UnsafeCell<u8>) is not Send in Rust, but would be read as &(u8, u8), which is. The impl is refused.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need3<A, B> {
    unsafe fn n();
    //@ req true;
    //@ ens is_Send(typeid(B)) == true;
}

pub struct Z {}
impl Need3<u8, [&'static (u8, UnsafeCell<u8>); 2]> for Z {
    unsafe fn n()
    //@ req true;
    //@ ens true;
    {}
}

fn main() {}
