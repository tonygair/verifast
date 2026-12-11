// SHOULD FAIL. Source: G284 attack3 c03, as written, with the bare cell. Position: pointee of a reference parameter; ghost code names u8.
// After stage 3 this one needs the ghost argument check to keep the mark (a *UnsafeCell<u8> passed where a *u8 is expected).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub unsafe fn move_share<'a>(x: &'a UnsafeCell<u8>)
//@ req thread_token(?t) &*& thread_token(?t1) &*& [_](<u8>.share)('a, t, x) &*& type_interp::<u8>();
//@ ens thread_token(t) &*& thread_token(t1) &*& [_](<u8>.share)('a, t1, x) &*& type_interp::<u8>();
{
    //@ Sync::sync::<u8>('a, t, t1, x);
}

fn main() {}
