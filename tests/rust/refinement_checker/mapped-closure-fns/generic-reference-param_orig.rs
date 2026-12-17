#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f<T: Copy + Into<u32>>(o: Option<&T>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &T| (*x).into() ^ *k)
    }
}

fn main() {}
