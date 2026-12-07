// T can be a type without values: then assume_init panics, with the line of the call
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;

unsafe fn f__VeriFast_closure<T: Copy + Into<u32>>(k: &u32, x: *const MaybeUninit<T>) -> u32 {
    unsafe { (*x).assume_init().into() ^ *k }
}

pub unsafe fn f<T: Copy + Into<u32>>(o: Option<*const MaybeUninit<T>>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
