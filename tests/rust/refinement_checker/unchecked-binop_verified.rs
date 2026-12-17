#![feature(core_intrinsics)]
#![allow(internal_features)]

pub unsafe fn f(x: usize, y: usize) -> usize {
    let r = unsafe { std::intrinsics::unchecked_sub(x, y) };
    r
}

fn main() {}
