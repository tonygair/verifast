// G332: a capture needs to be dropped, also for None
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

pub struct D(u32);

impl Drop for D {
    fn drop(&mut self) {}
}

unsafe fn f__VeriFast_closure(d: D, x: u32) -> u32 {
    let e = &d;
    e.0 ^ x
}

pub unsafe fn f(o: Option<u32>, d: D) -> Option<u32> {
    unsafe {
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(d, x)),
        }
    }
}

fn main() {}
