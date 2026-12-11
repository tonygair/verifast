// SHOULD FAIL (G266 stage 3 acceptance). Source: G284 attack3 c01. Position: Self of an inherent impl.
// Self = W<UnsafeCell<u8>> is not Sync in Rust; VeriFast's erased Self is W<u8>, which is.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<UnsafeCell<u8>> {
    pub unsafe fn sync_fact()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

fn main() {}
