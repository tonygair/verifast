#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<&mut u32>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: &mut u32| *x ^ *k)
    }
}

fn main() {}
