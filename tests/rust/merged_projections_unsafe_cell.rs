// As merged_projections_raw_ptr.rs, with u8 and UnsafeCell<u8>, which VeriFast does not tell apart (G133). `<u8 as Tr>::A` has the
// meaning that it has for u8 itself, so only the call for UnsafeCell<u8> is refused.

#![allow(dead_code)]

use std::cell::UnsafeCell;

pub trait Tr { type A; }
impl Tr for u8 { type A = u8; }
impl Tr for UnsafeCell<u8> { type A = u16; }

unsafe fn learn8<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
}

unsafe fn learn16<F: Tr<A = u16>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u16);
{
}

unsafe fn boom()
//@ req true;
//@ ens false;
{
    learn8::<u8>();
    learn16::<UnsafeCell<u8>>(); //~should_fail
    //@ assert typeid(u8) == typeid(u16);
    //@ assert std::mem::size_of::<u8>() == std::mem::size_of::<u16>();
}

fn main() {}
