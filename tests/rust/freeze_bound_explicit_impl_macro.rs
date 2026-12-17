// As freeze_bound_explicit_impl.rs; the impl comes out of a macro.

#![feature(freeze)]
#![feature(freeze_impls)]
#![allow(dead_code)]

use std::cell::UnsafeCell;

pub struct M { v: UnsafeCell<u8> }

macro_rules! claim_freeze {
    ($t:ty) => { unsafe impl std::marker::Freeze for $t {} }; //~should_fail
}

claim_freeze!(M);

fn main() {}
