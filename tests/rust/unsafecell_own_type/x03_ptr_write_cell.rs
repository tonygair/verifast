// HONEST (sound in Rust): a raw write of a whole UnsafeCell<u8> field with std::ptr::write. Must verify after stage 3 (with the G284 call
// refusal retired); today it may be refused by that refusal, which is a false refusal, not a should-fail.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct S { v: UnsafeCell<u8> }

unsafe fn store(this: *mut S, x: u8)
//@ req (*this).v |-> _;
//@ ens (*this).v |-> x;
{
    std::ptr::write(&raw mut (*this).v, UnsafeCell::new(x));
}

fn main() {}
