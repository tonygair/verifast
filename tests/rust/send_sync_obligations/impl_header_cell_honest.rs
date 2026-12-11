// SOUNDNESS (G284), must fail. Honest code that is refused: an impl of a trait with contracts, for a self type that spells an UnsafeCell,
// is refused whatever the contract says, here `ens result == 0`. (The check does not look at what the contract says about the type.)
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
