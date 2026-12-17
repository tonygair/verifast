#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::{unchecked_add, unchecked_sub};

unsafe fn add_exact(x: u8, y: u8) -> u8
//@ req x + y <= 255;
//@ ens result == x + y;
{
    unsafe { unchecked_add(x, y) }
}

unsafe fn add_one_too_many(x: u8, y: u8) -> u8
//@ req x + y <= 256;
//@ ens true;
{
    unsafe { unchecked_add(x, y) } //~should_fail
}

unsafe fn add_signed(x: i32, y: i32) -> i32
//@ req 0 <= x &*& 0 <= y;
//@ ens 0 <= result;
{
    unsafe { unchecked_add(x, y) } //~should_fail
}

fn main() {}
