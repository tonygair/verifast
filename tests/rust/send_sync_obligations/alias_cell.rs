// SOUNDNESS (G284), must fail. A type alias whose expansion has an UnsafeCell was W<u8> in ghost code: is_Sync(typeid(A)) held, and
// Sync::sync moved the share of a real &W<UnsafeCell<u8>> to another thread. Such an alias is no longer known to ghost code.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }
pub type A = W<UnsafeCell<u8>>;

pub unsafe fn move_share<'a>(x: &'a A)
//@ req thread_token(?t) &*& thread_token(?t1) &*& [_](<A>.share)('a, t, x) &*& type_interp::<A>();
//@ ens thread_token(t) &*& thread_token(t1) &*& [_](<A>.share)('a, t1, x) &*& type_interp::<A>();
{
    //@ Sync::sync::<A>('a, t, t1, x);
}

fn main() {}
