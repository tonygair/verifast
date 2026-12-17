// What is behind the outer reference is a reference, which has no interior mutability itself
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::cell::Cell;

unsafe fn f__VeriFast_closure(k: &u32, x: &&Cell<u32>) -> u32 {
    unsafe { (**x).get() ^ *k }
}

pub unsafe fn f(o: Option<&&Cell<u32>>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
