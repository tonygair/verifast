// VeriFast does not tell *const u8 and *mut u8 apart, so `<*const u8 as Tr>::A` and `<*mut u8 as Tr>::A` are one type for it. Neither
// impl is used for that type (G190). But before G133, the bounds of learn8 and learn16 gave it both meanings, and this verified
// without the line that should fail.

#![allow(dead_code)]

pub trait Tr { type A; }
impl Tr for *const u8 { type A = u8; }
impl Tr for *mut u8 { type A = u16; }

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
    learn8::<*const u8>(); //~should_fail
    learn16::<*mut u8>();
    //@ assert typeid(u8) == typeid(u16);
    //@ assert std::mem::size_of::<u8>() == std::mem::size_of::<u16>();
}

// Each of the two calls is refused.
unsafe fn other_call()
//@ req true;
//@ ens true;
{
    learn16::<*mut u8>(); //~should_fail
}

fn main() {}
