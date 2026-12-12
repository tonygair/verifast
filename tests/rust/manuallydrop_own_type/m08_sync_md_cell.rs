// SHOULD FAIL. Source: attack ucell stage 4 a01. Position: ManuallyDrop<UnsafeCell<u8>> is not Sync (rustc), as UnsafeCell<u8> is not.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<ManuallyDrop<UnsafeCell<u8>>>(); } }

fn main() {}
