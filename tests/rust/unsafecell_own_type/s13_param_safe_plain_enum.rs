// SHOULD FAIL. Source: c03 pattern with a plain enum (general.rsspec is_plain_enum LIMIT). Position: pointee of a reference parameter of a SAFE fn.
// The written contract asks for E's share (read-only, Freeze); it must not follow from the generated one (UnsafeCell<E>'s share).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub enum E { A, B }

pub fn erased_share<'a>(x: &'a UnsafeCell<E>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<E>.share('a, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
}

fn main() {}
