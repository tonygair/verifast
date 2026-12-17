// The named fn gets the reference that the capture was borrowed from
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(k: &u32, l: &u32, x: u32) -> u32 {
    *k - *l + x
}

pub unsafe fn f(o: Option<u32>, p: *const u32, q: *const u32) -> Option<u32> {
    unsafe {
        let k = &*p;
        let l = &*q;
        let _k = &*k;
        let l = &*l;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, l, x)),
        }
    }
}

fn main() {}
