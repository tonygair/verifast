#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;

pub unsafe fn f(o: Option<MaybeUninit<u16>>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: MaybeUninit<u16>| x.assume_init_read() as u32 ^ *k)
    }
}

fn main() {}
