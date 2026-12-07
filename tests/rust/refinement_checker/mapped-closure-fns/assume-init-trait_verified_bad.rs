// A trait method called assume_init, which gives the line of the call, for std's MaybeUninit
#![allow(dead_code, unused_variables, unused_unsafe, non_snake_case)]

use std::mem::MaybeUninit;
pub trait Tr {
    fn assume_init(self) -> u32;
}
impl Tr for (MaybeUninit<u16>,) {
    #[track_caller]
    fn assume_init(self) -> u32 {
        std::panic::Location::caller().line()
    }
}

unsafe fn f__VeriFast_closure(k: &u32, x: (MaybeUninit<u16>,)) -> u32 {
    unsafe { x.assume_init() ^ *k }
}

pub unsafe fn f(o: Option<(MaybeUninit<u16>,)>, k: &u32) -> Option<u32> {
    unsafe {
        let k = &*k;
        match o {
            None => None,
            Some(x) => Some(f__VeriFast_closure(k, x)),
        }
    }
}

fn main() {}
