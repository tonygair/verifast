#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<(&u32, u32)>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: (&u32, u32)| *x.0 ^ x.1 ^ *k)
    }
}

fn main() {}
