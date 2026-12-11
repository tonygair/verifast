// SHOULD FAIL. Source: G284 attack3 c01. Position: Self of an inherent impl; the trusted Sync::sync moves the share to another thread.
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
