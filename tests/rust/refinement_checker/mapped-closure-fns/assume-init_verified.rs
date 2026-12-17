// MaybeUninit::assume_init has #[track_caller], but it can't panic for an integer
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;

unsafe fn f__VeriFast_closure(k: &u32, x: MaybeUninit<u16>) -> u32 {
    unsafe { x.assume_init() as u32 ^ *k }
}

pub unsafe fn f(o: Option<MaybeUninit<u16>>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
