#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;

pub unsafe fn f<T: Copy + Into<u32>>(o: Option<*const MaybeUninit<T>>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: *const MaybeUninit<T>| (*x).assume_init().into() ^ *k)
    }
}

fn main() {}
