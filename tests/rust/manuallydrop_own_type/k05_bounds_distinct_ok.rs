// CONTROL, must verify. The bounds of m01 are satisfiable in Rust (ManuallyDrop<u8> and u8 are different types); nothing false follows,
// and what the bounds say holds.
#![crate_type = "lib"]
#![allow(unused)]
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn md<F: Tr<ManuallyDrop<u8>, Out = u8> + Tr<u8, Out = u16>>()
//@ req true;
//@ ens typeid(<F as Tr<ManuallyDrop<u8>>>::Out) == typeid(u8) && typeid(<F as Tr<u8>>::Out) == typeid(u16);
{
}
