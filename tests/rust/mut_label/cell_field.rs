// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
// Rust allows changing d.v, but the pointer to it also reaches d.b.
#![allow(dead_code)]
use std::cell::UnsafeCell;

#[repr(C)]
pub struct S { v: UnsafeCell<u8>, b: u8 }

unsafe fn cell_field() -> u8
//@ req true;
//@ ens result == 9;
{
    let /*@~mut@*/ d = S { v: UnsafeCell::new(7), b: 1 };
    let p = &raw const d.v as *mut S; //~should_fail
    (*p).b = 9;
    d.b
}

fn main() {}
