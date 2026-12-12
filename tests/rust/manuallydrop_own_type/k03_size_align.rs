// CONTROL, must verify (with the size and alignment facts of ManuallyDrop<T>: #[repr(transparent)]).
#![allow(dead_code)]
use std::mem::ManuallyDrop;

unsafe fn sz() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<u16>();
{
    std::mem::size_of::<ManuallyDrop<u16>>()
}

unsafe fn al() -> usize
//@ req true;
//@ ens result == std::mem::align_of::<u32>();
{
    std::mem::align_of::<ManuallyDrop<u32>>()
}

fn main() {}
