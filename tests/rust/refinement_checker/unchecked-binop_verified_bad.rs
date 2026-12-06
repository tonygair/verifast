// The plain subtraction has no undefined behavior on overflow.
#![feature(core_intrinsics)]
#![allow(internal_features)]

pub unsafe fn f(x: usize, y: usize) -> usize {
    let r = x - y;
    r
}

fn main() {}
