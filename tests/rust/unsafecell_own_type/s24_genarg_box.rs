// SHOULD FAIL. Position: explicit generic argument of a call, Box<UnsafeCell<u8>> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<Box<UnsafeCell<u8>>>(); } }

fn main() {}
