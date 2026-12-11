// SHOULD FAIL. Source: G284 attack3 c06. Run with -skip_specless_fns. Position: trait impl header; the trait fn has no contract and the impl fn's
// own contract names Self = W<UnsafeCell<u8>>, which is not Sync.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

pub trait Tr { unsafe fn f(); }

impl Tr for W<UnsafeCell<u8>> {
    unsafe fn f()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

fn main() {}
