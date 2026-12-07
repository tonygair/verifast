#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub struct D(u32);

impl Drop for D {
    fn drop(&mut self) {}
}

pub unsafe fn f(o: Option<u32>, d: D) -> Option<u32> {
    unsafe {
        o.map(move |x| {
            let e = &d;
            e.0 ^ x
        })
    }
}

fn main() {}
