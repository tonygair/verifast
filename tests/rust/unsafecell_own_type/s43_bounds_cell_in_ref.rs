// SHOULD FAIL. Source: G266 design-g266/p03_wrappers.rs (cell_in_ref). Position: typeid equality through clashing bounds, the cell behind a reference.
#![crate_type = "lib"]
#![allow(unused)]
use std::cell::UnsafeCell;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn cell_in_ref<'a, F: Tr<&'a UnsafeCell<u8>, Out = u8> + Tr<&'a u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
