// SHOULD FAIL. Source: G266 p03 (wrappers) / attack ucell stage 4 e15. Position: typeid equality through clashing trait bounds:
// Tr<ManuallyDrop<u8>, Out = u8> and Tr<u8, Out = u16> clash only if ManuallyDrop<u8> and u8 are one type.
#![crate_type = "lib"]
#![allow(unused)]
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn md<F: Tr<ManuallyDrop<u8>, Out = u8> + Tr<u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
