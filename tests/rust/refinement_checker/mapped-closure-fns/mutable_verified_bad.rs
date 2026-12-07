// A mutable reference is captured
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &mut u32, x: u32) -> u32 {
    *k = x;
    x
}

pub unsafe fn f(o: Option<u32>, k: &mut u32) -> Option<u32> {
    unsafe {
        let k = &mut *k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
