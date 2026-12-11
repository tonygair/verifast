// SHOULD FAIL. Source: G284 attack2 b04 (g284-attack2-20261211/b04_option_cell_header.rs). Position: trait impl header
// `impl Need for Option<UnsafeCell<u8>>`, carried through an associated type to generic code; goal: false via S.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Need {
    unsafe fn n();
    //@ req true;
    //@ ens is_Sync(typeid(Self)) == true;
}

impl Need for Option<UnsafeCell<u8>> {
    unsafe fn n()
    //@ req true;
    //@ ens true;
    {}
}

pub trait Mk { type Out; }
pub struct X {}
impl Mk for X { type Out = Option<UnsafeCell<u8>>; }

pub struct S { f: <X as Mk>::Out }

unsafe fn use_<M: Mk>()
where M::Out: Need
//@ req true;
//@ ens is_Sync(typeid(<M as Mk>::Out)) == true;
{
    <M::Out as Need>::n();
}

fn bad_top()
//@ req true;
//@ ens false;
{
    unsafe { use_::<X>(); }
    //@ if is_Sync(typeid(S)) {} else {}
}

fn main() {}
