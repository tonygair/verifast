#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::cell::Cell;

pub unsafe fn f(o: Option<&&Cell<u32>>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &&Cell<u32>| (**x).get() ^ *k)
    }
}

fn main() {}
