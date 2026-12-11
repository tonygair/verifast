// CONTROL, must verify today and after stage 3. UnsafeCell::new and into_inner keep the value.
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn roundtrip(v: u8) -> u8
//@ req true;
//@ ens result == v;
{
    let c = UnsafeCell::new(v);
    c.into_inner()
}

fn main() {}
