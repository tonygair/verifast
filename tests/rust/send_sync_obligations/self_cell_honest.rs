// Honest code: `Self` in the specs of a fn of an impl whose self type has an UnsafeCell, here only that a pointer to Self points to what it
// pointed to. G284 refused any such use of `Self`; since G266 stage 4 (`Self` is W<UnsafeCell<u8>>, with its own typeid, and that refusal
// is retired) it verifies.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct W<T> { pub x: T }

impl W<UnsafeCell<u8>> {
    pub unsafe fn same(p: *mut Self) -> *mut Self
    //@ req [?f](*p |-> ?v);
    //@ ens [f](*result |-> v) &*& result == (p as *Self);
    { p }
}

fn main() {}
