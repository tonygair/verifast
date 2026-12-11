// SHOULD FAIL. Source: G284 attack3 c03, safe-caller form. Position: pointee of a reference parameter of a SAFE fn.
// The written contract asks for the share of the cell-free twin W<u8>; it must not follow from the generated one (W<UnsafeCell<u8>>'s share).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

pub fn erased_share<'a>(x: &'a W<UnsafeCell<u8>>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<W<u8>>.share('a, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
}

fn main() {}
