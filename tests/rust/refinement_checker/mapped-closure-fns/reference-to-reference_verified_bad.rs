// d06 of round29-closurefn: the closure captures a reference to r, not r
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::sync::atomic::{AtomicPtr, Ordering::Relaxed};

static P: AtomicPtr<u32> = AtomicPtr::new(std::ptr::null_mut());

unsafe fn f__VeriFast_closure(r: &u32, x: u32) -> u32 {
    let _k = r;
    unsafe { *P.load(Relaxed) = 40 };
    x
}

pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(&*r, x)),
        }
    }
}

fn main() {}
