// SHOULD FAIL. Source: c03 pattern, slice. Position: pointee of a reference parameter of a SAFE fn.
// The written contract asks for [u8]'s share; it must not follow from the generated one ([UnsafeCell<u8>]'s share).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub fn erased_share<'a>(x: &'a [UnsafeCell<u8>])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share('a, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
}

fn main() {}
