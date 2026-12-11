// SHOULD FAIL. Source: G284 attack3 c03, as written. Position: pointee of a reference parameter; ghost code names the erased twin W<u8>.
// After stage 3 this one needs the ghost argument check to keep the mark (a *W<UnsafeCell<u8>> passed where a *W<u8> is expected).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

pub unsafe fn move_share<'a>(x: &'a W<UnsafeCell<u8>>)
//@ req thread_token(?t) &*& thread_token(?t1) &*& [_](<W<u8>>.share)('a, t, x) &*& type_interp::<W<u8>>();
//@ ens thread_token(t) &*& thread_token(t1) &*& [_](<W<u8>>.share)('a, t1, x) &*& type_interp::<W<u8>>();
{
    //@ Sync::sync::<W<u8>>('a, t, t1, x);
}

fn main() {}
