// SHOULD FAIL. Source: cell_genargs.rs pattern. Position: explicit generic argument of a call, W<UnsafeCell<u8>> (not Sync).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

unsafe fn needs_sync<S>()
//@ req is_Sync(typeid(S)) == true;
//@ ens true;
{}

fn bad() { unsafe { needs_sync::<W<UnsafeCell<u8>>>(); } }

fn main() {}
