#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;
#[derive(Clone, Copy)]
pub enum Empty {}

pub unsafe fn f(o: Option<MaybeUninit<Empty>>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: MaybeUninit<Empty>| { let _e = x.assume_init(); *k })
    }
}

fn main() {}
