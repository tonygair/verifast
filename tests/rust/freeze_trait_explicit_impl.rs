// The trait of freeze_trait.rs, in a crate with an `unsafe impl Freeze`. It is false: E has an UnsafeCell. So Op is implemented for E, and the fact
// would be wrong for it. The crate is refused, as without the trait (see freeze_bound_explicit_impl.rs).

#![feature(freeze)]
#![feature(freeze_impls)]
#![allow(dead_code)]

use std::cell::UnsafeCell;
use std::marker::Freeze;

pub enum E { A(UnsafeCell<u8>), B }

unsafe impl Freeze for E {} //~should_fail

trait Marker {}
impl<T: Freeze> Marker for T {}

trait Op: Marker {
    fn op(x: *mut Self);
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);
}

impl<T: Marker> Op for T {
    fn op(_x: *mut T)
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {}
}

fn main() {}
