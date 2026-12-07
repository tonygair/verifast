#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<u32>, k: &u32) -> Option<u32> {
    unsafe {
        let c = |x: u32| *k ^ x;
        o.map(c)
    }
}

fn main() {}
