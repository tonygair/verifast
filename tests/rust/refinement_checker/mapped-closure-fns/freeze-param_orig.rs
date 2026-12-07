#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]
#![feature(freeze)]

use std::marker::Freeze;

pub unsafe fn f<T: Copy + Into<u32> + Freeze>(o: Option<&T>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &T| (*x).into() ^ *k)
    }
}

fn main() {}
