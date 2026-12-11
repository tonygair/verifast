// SHOULD FAIL. Source: send_sync_obligations/cell_genargs.rs pattern. Position: explicit generic argument of a call, UnsafeCell<u8> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<UnsafeCell<u8>>(); } }

fn main() {}
