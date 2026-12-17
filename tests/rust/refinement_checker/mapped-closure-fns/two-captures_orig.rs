#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<u32>, p: *const u32, q: *const u32) -> Option<u32> {
    unsafe {
        let k = &*p;
        let l = &*q;
        o.map(|x| *k - *l + x)
    }
}

fn main() {}
