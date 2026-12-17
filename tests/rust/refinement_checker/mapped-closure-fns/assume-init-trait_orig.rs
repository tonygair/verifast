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

pub unsafe fn f(o: Option<(MaybeUninit<u16>,)>, k: &u32) -> Option<u32> {
    unsafe {
        o.map(|x: (MaybeUninit<u16>,)| x.assume_init() ^ *k)
    }
}

fn main() {}
