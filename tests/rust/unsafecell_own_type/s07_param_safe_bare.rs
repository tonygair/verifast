// SHOULD FAIL. Source: c03 pattern, bare cell. Position: pointee of a reference parameter of a SAFE fn.
// The written contract asks for what a &'a u8 gives (a fractured borrow of the contents: read-only for 'a); it must not follow from the
// generated contract for a &'a UnsafeCell<u8>. The same fn with x: &'a u8 verifies (twin checked by hand on 2fc490fe).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub fn erased_share<'a>(x: &'a UnsafeCell<u8>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
}

fn main() {}
