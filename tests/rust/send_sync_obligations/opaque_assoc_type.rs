// An associated type that is an `impl Trait`: VeriFast doesn't know what it stands for (here an UnsafeCell). It used to crash on it.
#![feature(impl_trait_in_assoc_type)]
#![allow(dead_code)]

use std::cell::UnsafeCell;

pub trait Any2 {}
impl<T> Any2 for UnsafeCell<T> {}

pub trait Op {
    type Out;
    fn mk() -> Self::Out;
}

pub struct X {}

impl Op for X {
    type Out = impl Any2;
    fn mk() -> Self::Out { UnsafeCell::new(1u32) }
}

pub struct S { v: <X as Op>::Out }

/*@
lem s_is_sync()
    req true;
    ens is_Sync(typeid(S)) == true; //~should_fail
{}
@*/

fn main() {}
