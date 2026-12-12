// SHOULD FAIL. Source: G266 p03 (`cell_and_manually_drop`). Position: bounds on UnsafeCell<u8> against ManuallyDrop<u8>: two different
// types in Rust, so these bounds are satisfiable and typeid(u8) == typeid(u16) must not follow.
#![crate_type = "lib"]
#![allow(unused)]
use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn cell_and_manually_drop<F: Tr<UnsafeCell<u8>, Out = u8> + Tr<ManuallyDrop<u8>, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
