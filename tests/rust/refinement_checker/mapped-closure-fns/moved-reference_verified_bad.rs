// b02 of round29-closurefn: the captured reference is not borrowed right before the call
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

unsafe fn f__VeriFast_closure(r: &u32, x: u32) -> u32 {
    *r ^ x
}

pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        *p = 40;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(r, x)),
        }
    }
}

fn main() {}
