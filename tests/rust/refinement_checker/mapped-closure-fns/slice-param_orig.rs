#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<&[u32]>, k: &u32) -> Option<usize> {
    unsafe {
        o.map(|x: &[u32]| (*x).len() ^ *k as usize)
    }
}

fn main() {}
