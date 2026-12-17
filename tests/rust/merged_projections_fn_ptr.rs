// As merged_projections_raw_ptr.rs, with two fn pointer types, which VeriFast does not tell apart (G133).

#![allow(dead_code)]

pub trait Tr { type A; }
impl Tr for fn(u8) -> u8 { type A = u8; }
impl Tr for fn(u16) -> u8 { type A = u16; }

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
    learn8::<fn(u8) -> u8>(); //~should_fail
    learn16::<fn(u16) -> u8>();
    //@ assert typeid(u8) == typeid(u16);
    //@ assert std::mem::size_of::<u8>() == std::mem::size_of::<u16>();
}

fn main() {}
