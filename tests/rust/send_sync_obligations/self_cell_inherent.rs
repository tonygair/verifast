// SOUNDNESS (G284), must fail. In a fn of an inherent impl whose self type has an UnsafeCell, `Self` in the specs and ghost code was the
// cell-free twin W<u8>, which is Sync. So Sync::sync moved the share of a real &W<UnsafeCell<u8>> (not Sync in Rust) to another thread.
// `Self` is now refused there.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<UnsafeCell<u8>> {
    pub unsafe fn move_share<'a>(&'a self)
    //@ req thread_token(?t) &*& thread_token(?t1) &*& [_](<Self>.share)('a, t, self) &*& type_interp::<Self>();
    //@ ens thread_token(t) &*& thread_token(t1) &*& [_](<Self>.share)('a, t1, self) &*& type_interp::<Self>();
    {
        //@ Sync::sync::<Self>('a, t, t1, self);
    }
}

fn main() {}
