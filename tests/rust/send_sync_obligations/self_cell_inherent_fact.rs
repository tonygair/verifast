// SOUNDNESS (G284), must fail. The fact itself: is_Sync(typeid(Self)) for Self = W<UnsafeCell<u8>>, false in Rust, held (as W<u8>).
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<W<UnsafeCell<u8>>> {
    pub unsafe fn sync_fact()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true &*& is_Send(typeid(Self)) == true;
    {}
}

fn main() {}
