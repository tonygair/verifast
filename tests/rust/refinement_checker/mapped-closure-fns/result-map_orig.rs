#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Result<u32, u32>, k: &u32) -> Result<u32, u32> {
    unsafe {
        o.map(|x| *k ^ x)
    }
}

fn main() {}
