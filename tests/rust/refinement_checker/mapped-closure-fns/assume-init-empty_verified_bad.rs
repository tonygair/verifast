// assume_init panics for a type without values, with the line of the call
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;
#[derive(Clone, Copy)]
pub enum Empty {}

unsafe fn f__VeriFast_closure(k: &u32, x: MaybeUninit<Empty>) -> u32 {
    unsafe { let _e = x.assume_init(); *k }
}

pub unsafe fn f(o: Option<MaybeUninit<Empty>>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
