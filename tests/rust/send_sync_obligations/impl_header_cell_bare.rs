// SOUNDNESS (G284), must fail. As impl_header_cell_self.rs, with the self type an UnsafeCell itself: it would be checked as u16, which is
// Sync, and consume::<X>() would get that UnsafeCell<u16> is Sync. The impl is refused.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl Need for UnsafeCell<u16> {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
    {}
}

pub trait Mk { type Out: Need; }
pub struct X {}
impl Mk for X { type Out = UnsafeCell<u16>; }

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
