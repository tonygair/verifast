// CONTROL, must verify. A struct field of type ManuallyDrop<u32>: its place holds a u32 (one points_to chunk), written through the
// field and read through a raw pointer to u32.
#![allow(dead_code)]
use std::mem::ManuallyDrop;

pub struct S { pub m: ManuallyDrop<u32>, pub n: u8 }

unsafe fn write_read(p: *mut S) -> u32
//@ req (*p).m |-> _;
//@ ens (*p).m |-> 7 &*& result == 7;
{
    (*p).m = ManuallyDrop::new(7);
    *(&raw const (*p).m as *const u32)
}

fn main() {}
