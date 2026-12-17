#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<u32>, k: u32) -> Option<u32> {
    unsafe {
        o.map(move |x| k ^ x)
    }
}

fn main() {}
