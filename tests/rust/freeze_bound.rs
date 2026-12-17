// `is_Freeze(typeid(T))` in the generated contract of a safe fn. It is there exactly if rustc guarantees `T: Freeze` at
// every instantiation: T is bounded by the Freeze lang item, or by a crate-private trait whose only impl is
// `impl<U: Freeze> Tr for U` (as core's slice::sort::shared::FreezeMarker). It never depends on a trait's name (see
// freeze_bound_refused.rs). As for Send and Sync, it is a precondition, so verified callers have to prove it.
//
// In each fn below, the explicit spec's `is_Freeze` has to follow from the generated contract.

#![feature(freeze)]
#![allow(dead_code)]

use std::marker::Freeze;

fn direct_bound<T: Freeze>(_x: *mut T)
//@ req thread_token(?t) &*& is_Freeze(typeid(T)) == true;
//@ ens thread_token(t);
{}

trait Marker {}
impl<T: Freeze> Marker for T {}

fn marker_bound<T: Marker>(_x: *mut T)
//@ req thread_token(?t) &*& is_Freeze(typeid(T)) == true;
//@ ens thread_token(t);
{}

// A bounded caller has the fact from its own contract.
fn bounded_caller<U, T>(_y: *mut U, x: *mut T)
where
    T: Marker,
//@ req thread_token(?t) &*& is_Freeze(typeid(T)) == true;
//@ ens thread_token(t);
{
    marker_bound(x);
}

trait Op {
    fn op(x: *mut Self);
}

// The bound of the impl block. (Op::op has no contract here, so no verified code can call it through the trait; see
// freeze_bound_trait_fn.rs for a trait fn that has one.)
impl<T: Marker> Op for T {
    fn op(x: *mut T)
    //@ req thread_token(?t) &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {
        marker_bound(x);
    }
}

// rustc accepts this call, but there is no fact about a concrete type, so a verified caller cannot make it.
fn concrete_caller(x: *mut u8)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    marker_bound(x); //~should_fail
}

fn main() {}
