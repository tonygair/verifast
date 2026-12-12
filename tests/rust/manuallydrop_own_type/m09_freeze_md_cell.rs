// SHOULD FAIL. Source: attack ucell stage 4 a10. Position: ManuallyDrop<UnsafeCell<u8>> is not Freeze (rustc).
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

unsafe fn needs_freeze<S>()
//@ req is_Freeze(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_freeze::<ManuallyDrop<UnsafeCell<u8>>>(); } }

fn main() {}
