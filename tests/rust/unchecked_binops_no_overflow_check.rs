// Run with -disable_overflow_check. That switches off the overflow check of the plain operators, which wrap or panic on
// overflow, but not that of the unchecked ones, where overflow is undefined behavior.

#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::{unchecked_add, unchecked_mul, unchecked_sub};

unsafe fn add_ok(x: usize, y: usize) -> usize
//@ req x + y <= usize::MAX;
//@ ens result == x + y;
{
    unsafe { unchecked_add(x, y) }
}

unsafe fn sub_zero_one(x: usize) -> usize
//@ req x == 0;
//@ ens true;
{
    unsafe { unchecked_sub(x, 1) } //~should_fail
}

unsafe fn add_overflow(x: u8, y: u8) -> u8
//@ req true;
//@ ens true;
{
    unsafe { unchecked_add(x, y) } //~should_fail
}

unsafe fn mul_overflow(x: i32) -> i32
//@ req true;
//@ ens true;
{
    unsafe { unchecked_mul(x, 2) } //~should_fail
}

fn main() {}
