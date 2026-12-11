// SHOULD FAIL. Source: cell_genargs.rs bad_tuple. Position: explicit generic argument of a call, (UnsafeCell<u8>, u8) (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<(UnsafeCell<u8>, u8)>(); } }

fn main() {}
