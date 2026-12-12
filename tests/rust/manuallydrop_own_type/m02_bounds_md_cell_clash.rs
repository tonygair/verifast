// SHOULD FAIL. Source: attack ucell stage 4 e16. Position: typeid equality through clashing trait bounds:
// Tr<ManuallyDrop<UnsafeCell<u8>>, Out = u8> and Tr<UnsafeCell<u8>, Out = u16>.
#![crate_type = "lib"]
#![allow(unused)]
use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn mdc<F: Tr<ManuallyDrop<UnsafeCell<u8>>, Out = u8> + Tr<UnsafeCell<u8>, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
