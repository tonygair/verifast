// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
// Rust allows changing d.s.v, but the pointer to it also reaches d.s.b.
#![allow(dead_code)]
use std::cell::UnsafeCell;

#[repr(C)]
pub struct S { v: UnsafeCell<u8>, b: u8 }

pub struct N { s: S, c: u8 }

unsafe fn nested_cell_field() -> u8
//@ req true;
//@ ens result == 9;
{
    let /*@~mut@*/ d = N { s: S { v: UnsafeCell::new(7), b: 1 }, c: 2 };
    let p = &raw const d.s.v as *mut S; //~should_fail
    (*p).b = 9;
    d.s.b
}

fn main() {}
