// `intrinsics::unchecked_{add,sub,mul}` (MIR BinOp::{Add,Sub,Mul}Unchecked). Overflow is undefined behavior, so each
// call must be shown not to overflow; then the result is the exact one.

#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::intrinsics::{unchecked_add, unchecked_mul, unchecked_sub};

unsafe fn sub(x: usize, y: usize) -> usize
//@ req y <= x;
//@ ens result == x - y;
{
    unsafe { unchecked_sub(x, y) }
}

unsafe fn add(x: usize, y: usize) -> usize
//@ req x + y <= usize::MAX;
//@ ens result == x + y;
{
    unsafe { unchecked_add(x, y) }
}

unsafe fn mul3(x: u8) -> u8
//@ req x <= 85;
//@ ens result == x * 3;
{
    unsafe { unchecked_mul(x, 3) }
}

unsafe fn sub_signed(x: i32) -> i32
//@ req -2147483648 < x;
//@ ens result == x - 1;
{
    unsafe { unchecked_sub(x, 1) }
}

unsafe fn sub_overflow(x: usize, y: usize) -> usize
//@ req true;
//@ ens true;
{
    unsafe { unchecked_sub(x, y) } //~should_fail
}

unsafe fn add_overflow(x: usize) -> usize
//@ req true;
//@ ens true;
{
    unsafe { unchecked_add(x, 1) } //~should_fail
}

unsafe fn mul_overflow(x: u8) -> u8
//@ req x <= 86;
//@ ens true;
{
    unsafe { unchecked_mul(x, 3) } //~should_fail
}

unsafe fn sub_signed_overflow(x: i32) -> i32
//@ req true;
//@ ens true;
{
    unsafe { unchecked_sub(x, 1) } //~should_fail
}

unsafe fn sub_wrong(x: usize, y: usize) -> usize
//@ req y <= x;
//@ ens result == x - y + 1; //~should_fail
{
    unsafe { unchecked_sub(x, y) }
}

fn main() {}
