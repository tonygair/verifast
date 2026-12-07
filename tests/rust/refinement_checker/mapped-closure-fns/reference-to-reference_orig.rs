#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::sync::atomic::{AtomicPtr, Ordering::Relaxed};

static P: AtomicPtr<u32> = AtomicPtr::new(std::ptr::null_mut());

pub unsafe fn f(o: Option<u32>, p: *const u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        o.map(|x| {
            let _k = r;
            *P.load(Relaxed) = 40;
            x
        })
    }
}

fn main() {}
