// SHOULD FAIL. Source: G266 p03 (`cell_in_ref`, with ManuallyDrop). Position: the mark below a shared reference: &ManuallyDrop<u8> and
// &u8 are different types in Rust.
#![crate_type = "lib"]
#![allow(unused)]
use std::mem::ManuallyDrop;

pub trait Tr<A: ?Sized> { type Out; }

pub unsafe fn md_in_ref<'a, F: Tr<&'a ManuallyDrop<u8>, Out = u8> + Tr<&'a u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16);
{
}
