// A trait fn with a contract, and an impl whose bound gives `is_Freeze(typeid(T))` (see freeze_bound.rs). A caller through
// the trait does not prove the fact, so the impl fn may not require it. Otherwise `caller` would give it for every type
// that rustc says is Freeze, also one whose share predicate (defined in its crate) writes its bytes.

#![feature(freeze)]
#![allow(dead_code)]

use std::marker::Freeze;

trait Marker {}
impl<T: Freeze> Marker for T {}

trait Op {
    fn op(x: *mut Self);
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
}

impl<T: Marker> Op for T {
    // Refused twice: the spec does not follow from the generated contract, nor from the trait fn's.
    fn op(_x: *mut T) //~should_fail
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true; //~should_fail
    //@ ens thread_token(t);
    {}
}

fn caller<T: Op>(x: *mut T)
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    T::op(x);
}

fn main() {}
