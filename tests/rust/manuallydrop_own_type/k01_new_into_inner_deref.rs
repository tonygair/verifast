// CONTROL, must verify. ManuallyDrop::new keeps the value: a ManuallyDrop<T> value is a T value (#[repr(transparent)]).
#![allow(dead_code)]
use std::mem::ManuallyDrop;

unsafe fn roundtrip(v: u16) -> u16
//@ req true;
//@ ens result == v;
{
    let m = ManuallyDrop::new(v);
    std::mem::transmute::<ManuallyDrop<u16>, u16>(m)
}

unsafe fn through_ptr(v: u8) -> u8
//@ req true;
//@ ens result == v;
{
    let mut m = ManuallyDrop::new(v);
    let p = &raw mut m as *mut u8;
    std::ptr::read(p)
}

fn main() {}
