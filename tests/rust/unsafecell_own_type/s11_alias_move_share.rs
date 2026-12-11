// SHOULD FAIL. Source: G284 attack3 c02 (move_share). Position: a type alias naming a cell type, used in a contract and in ghost code.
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
