// SHOULD FAIL. Source: cell_genargs.rs bad_option. Position: explicit generic argument of a call, Option<UnsafeCell<u8>> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<Option<UnsafeCell<u8>>>(); } }

fn main() {}
