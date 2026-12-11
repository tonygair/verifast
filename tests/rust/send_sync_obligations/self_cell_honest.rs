// SOUNDNESS (G284), must fail. Honest code that is refused: any use of `Self` in the specs or ghost code of a fn of an impl whose self type
// has an UnsafeCell, whatever is said about it. Here only that a pointer to Self points to what it pointed to. (Spelling the type out,
// `*W<UnsafeCell<u8>>`, is not possible in ghost code either; the erased spelling `*W<u8>` is accepted.)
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
