// SHOULD FAIL. Position: generic argument inferred from a reference argument, T = UnsafeCell<u8> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

unsafe fn needs_sync_ref<T>(_x: &T)
//@ req is_Sync(typeid(T)) == true;
//@ ens true;
{}

fn bad(c: &UnsafeCell<u8>) { unsafe { needs_sync_ref(c); } }

fn main() {}
