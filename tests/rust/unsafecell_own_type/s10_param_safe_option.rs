// SHOULD FAIL. Source: c03 pattern, Option. Position: pointee of a reference parameter of a SAFE fn.
// The written contract asks for Option<u8>'s share; it must not follow from the generated one (Option<UnsafeCell<u8>>'s share).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub fn erased_share<'a>(x: &'a Option<UnsafeCell<u8>>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<std::option::Option<u8>>.share('a, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
}

fn main() {}
