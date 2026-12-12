// Honest code: an impl of a trait with contracts, for a self type that spells an UnsafeCell, here with `ens result == 0`. G284 refused it
// whatever the contract said; since G266 stage 4 (UnsafeCell<T> has a typeid of its own, and that refusal is retired) it verifies.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct My<T> { pub x: T }

pub trait Zero {
    unsafe fn z() -> u8;
    //@ req true;
    //@ ens result == 0;
}

impl Zero for My<UnsafeCell<u8>> {
    unsafe fn z() -> u8
    //@ req true;
    //@ ens result == 0;
    { 0 }
}

fn main() {}
