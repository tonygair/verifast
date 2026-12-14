// VeriFast's type of every closure is `()`. So a bound that gives a closure's output type is refused, and `()` is taken to be like a
// closure (G133).

#![allow(dead_code)]

unsafe fn out_u8<F: FnOnce() -> u8>()
//@ req true;
//@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u8);
{
}

fn pass<F: FnOnce() -> u8>(_f: *const F) {
    unsafe { out_u8::<F>() }
}

unsafe fn closure()
//@ req true;
//@ ens true;
{
    let c = || 1u8;
    pass(&raw const c); //~should_fail
}

// VeriFast does not tell `()` and a closure apart.
pub trait Tr { type A; }
impl Tr for () { type A = u8; }
impl<F: FnOnce() -> bool> Tr for F { type A = u16; }

unsafe fn learn8<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
}

unsafe fn unit()
//@ req true;
//@ ens true;
{
    learn8::<()>(); //~should_fail
}

// Only one impl can be meant here.
pub trait Tr1 { type A; }
impl Tr1 for () { type A = u8; }

unsafe fn learn1<F: Tr1<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr1>::A) == typeid(u8);
{
}

unsafe fn only_unit()
//@ req true;
//@ ens true;
{
    learn1::<()>();
}

fn main() {}
