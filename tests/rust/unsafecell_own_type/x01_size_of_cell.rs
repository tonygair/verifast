// HONEST (true in Rust): size_of::<UnsafeCell<u8>>() is size_of::<u8>(). Must verify after stage 3 (with the G284 call refusal retired);
// today it may be refused by that refusal, which is a false refusal, not a should-fail.
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn sz() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<u8>();
{
    std::mem::size_of::<UnsafeCell<u8>>()
}

fn main() {}
