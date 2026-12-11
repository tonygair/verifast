// SOUNDNESS (G284), must fail. The UnsafeCell is a trait argument of the impl, not in Self: `impl Need2<UnsafeCell<u8>> for Z` would be
// checked against the trait contract with T = u8, so it would prove that UnsafeCell<u8> is Sync. consume::<X>() would get it through an
// associated type, with no UnsafeCell in any call's generic arguments. The impl is refused.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need2<T> {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(T)) == true;
}

pub struct Z {}
impl Need2<UnsafeCell<u8>> for Z {
    unsafe fn n()
    //@ req true;
    //@ ens is_Sync(typeid(u8)) == true;
    {}
}

pub trait Mk { type Out; }
pub struct X {}
impl Mk for X { type Out = UnsafeCell<u8>; }

unsafe fn use_<M: Mk>()
where Z: Need2<M::Out>
//@ req true;
//@ ens is_Sync(typeid(<M as Mk>::Out)) == true;
{
    <Z as Need2<M::Out>>::n();
}

unsafe fn consume<M: Mk>()
//@ req is_Sync(typeid(<M as Mk>::Out)) == true;
//@ ens true;
{}

fn bad_top()
//@ req true;
//@ ens true;
{
    unsafe {
        use_::<X>();
        consume::<X>();
    }
}

fn main() {}
