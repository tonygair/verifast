// SOUNDNESS (G284), must fail. A trait whose fn contract says Self is Sync, implemented for a type with an UnsafeCell. VeriFast does not
// tell UnsafeCell<T> apart from T, so the impl would be checked with Self = My<u8>, for which the contract holds. Generic code then carries
// the fact to callers with no UnsafeCell in any call's generic arguments: consume::<X>() would get that My<UnsafeCell<u8>> is Sync, which is
// false in Rust. The impl is refused.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct My<T> { pub x: T }

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl Need for My<UnsafeCell<u8>> {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

pub trait Mk { type Out: Need; }
pub struct X {}
impl Mk for X { type Out = My<UnsafeCell<u8>>; }

fn use_<M: Mk>()
//@ req true;
//@ ens is_Sync(typeid(<M as Mk>::Out)) == true;
{
    unsafe { <M::Out as Need>::n(); }
}

unsafe fn consume<M: Mk>()
//@ req is_Sync(typeid(<M as Mk>::Out)) == true;
//@ ens true;
{}

fn bad_top()
//@ req true;
//@ ens true;
{
    use_::<X>();
    unsafe { consume::<X>(); }
}

fn main() {}
