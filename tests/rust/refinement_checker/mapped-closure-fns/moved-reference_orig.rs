#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        *p = 40;
        o.map(move |x| *r ^ x)
    }
}

fn main() {}
