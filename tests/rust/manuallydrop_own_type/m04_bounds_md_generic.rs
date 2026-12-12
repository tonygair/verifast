// SHOULD FAIL. Position: as m01, with a type parameter: Tr<ManuallyDrop<T>, Out = u8> and Tr<T, Out = u16>.
#![crate_type = "lib"]
#![allow(unused)]
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn md_gen<T, F: Tr<ManuallyDrop<T>, Out = u8> + Tr<T, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
