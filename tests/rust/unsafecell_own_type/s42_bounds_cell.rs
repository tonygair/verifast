// SHOULD FAIL. Source: G266 design-g266/p03_wrappers.rs (cell). Position: typeid equality through clashing trait bounds:
// Tr<UnsafeCell<u8>, Out = u8> and Tr<u8, Out = u16> clash only if UnsafeCell<u8> and u8 are one type.
#![crate_type = "lib"]
#![allow(unused)]
use std::cell::UnsafeCell;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn cell<F: Tr<UnsafeCell<u8>, Out = u8> + Tr<u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
