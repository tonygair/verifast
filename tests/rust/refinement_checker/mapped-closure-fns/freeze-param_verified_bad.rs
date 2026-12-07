// The bound says that T has no interior mutability, but anyone can write that bound
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]
#![feature(freeze)]

use std::marker::Freeze;

unsafe fn f__VeriFast_closure<T: Copy + Into<u32> + Freeze>(k: &u32, x: &T) -> u32 {
    unsafe { (*x).into() ^ *k }
}

pub unsafe fn f<T: Copy + Into<u32> + Freeze>(o: Option<&T>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
