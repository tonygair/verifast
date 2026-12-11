// verifast_options{ignore_unwind_paths skip_specless_fns}
#![feature(specialization)]
#![allow(incomplete_features)]

// A call of a trait fn may be routed to an impl (and use that impl's spec) only if no other impl can be the one that
// applies (G141). Otherwise the trait fn's own spec is used. Each fn below that claims more has a counterexample, given
// with it.

pub trait Marker {}

pub trait T {
    unsafe fn f() -> u8;
    //@ req true;
    //@ ens true;
}

// 1. The only impl: routed, also though it has a where-clause (the call is well-typed only if that holds).
pub struct One<X> { x: X }
impl<X: Marker> T for One<X> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn one<X: Marker>() -> u8
//@ req true;
//@ ens result == 1;
{ <One<X> as T>::f() }

// The where-clause is not known to hold for X itself; that `One<X>: T` holds is enough.
pub unsafe fn one_assumed<X>() -> u8 where One<X>: T
//@ req true;
//@ ens true;
{ <One<X> as T>::f() }

// 2. A specialized impl, whose where-clause need not hold: spec_f::<u8>() is 0.
pub struct Spec<X> { x: X }
impl<X> T for Spec<X> { default unsafe fn f() -> u8 { 0 } }
impl<X: Marker> T for Spec<X> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn spec_f<X>() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{ <Spec<X> as T>::f() }

pub unsafe fn spec_f_trait_spec<X>() -> u8
//@ req true;
//@ ens true;
{ <Spec<X> as T>::f() }

// 3. rustc rejects two impls that differ only in a lifetime (E0119, also with specialization), except inside fn pointer
// types: these are two impls for two types, and h_static() is 0.
pub struct H<X> { x: X }
impl T for H<fn(&'static u8)> { unsafe fn f() -> u8 { 0 } }
impl T for H<for<'a> fn(&'a u8)> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn h_static() -> u8
//@ req true;
//@ ens result == 1;
{ <H<fn(&'static u8)> as T>::f() } //~should_fail

// An impl for one lifetime only is still the only impl.
pub struct Lft<'a> { x: &'a u8 }
impl T for Lft<'static> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn lft_static() -> u8
//@ req true;
//@ ens result == 1;
{ <Lft<'static> as T>::f() }

// 4. `Box` is fundamental: a crate that depends on this one can have `struct Loc; impl T for Box<Loc> { .. 0 .. }`.
impl<X: Marker> T for Box<X> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn box_f<X>() -> u8 where Box<X>: T
//@ req true;
//@ ens result == 1; //~should_fail
{ <Box<X> as T>::f() }

// 5. Disjoint impls: each call on a concrete type is routed to the impl for that type.
pub struct D<X> { x: X }
impl T for D<u8> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 8;
    { 8 }
}
impl T for D<u16> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 16;
    { 16 }
}
pub unsafe fn disjoint() -> u8
//@ req true;
//@ ens result == 8;
{ <D<u16> as T>::f(); <D<u8> as T>::f() }

pub unsafe fn disjoint_wrong() -> u8
//@ req true;
//@ ens result == 16; //~should_fail
{ <D<u8> as T>::f() }

// 6. Types that VeriFast identifies but Rust tells apart: `*const X` and `*mut X`; `UnsafeCell<X>` and `X`. Each pair below is
// two impls for two types. ptr_const() and cell() are 0.
pub struct Q<X> { x: X }
impl T for Q<*const u8> { unsafe fn f() -> u8 { 0 } }
impl T for Q<*mut u8> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn ptr_const() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{ <Q<*const u8> as T>::f() }

pub unsafe fn ptr_mut() -> u8
//@ req true;
//@ ens result == 1;
{ <Q<*mut u8> as T>::f() }

impl T for Q<std::cell::UnsafeCell<u8>> { unsafe fn f() -> u8 { 0 } }
impl T for Q<u8> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn cell() -> u8
//@ req true;
//@ ens result == 1;
{ <Q<std::cell::UnsafeCell<u8>> as T>::f() } //~should_fail (G284: a call with an UnsafeCell in its generic arguments is refused)

// The same through a generic impl: its header matches both members of a pair, with X bound to the Rust type.
pub struct R<X> { x: X }
impl<X> T for R<*const X> { unsafe fn f() -> u8 { 0 } }
impl<X> T for R<*mut X> {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn generic_ptr_const<X>() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{ <R<*const X> as T>::f() }

// 7. Blanket impls. Another crate can have `struct Loc; impl B1 for Loc`, as Loc does not implement Marker.
pub trait B1 {
    unsafe fn f() -> u8;
    //@ req true;
    //@ ens true;
}
impl<X: Marker> B1 for X {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn blanket_bounded<X: B1>() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{ <X as B1>::f() }

// blanket_spec::<u8>() is 0.
pub trait B2 {
    unsafe fn f() -> u8;
    //@ req true;
    //@ ens true;
}
impl<X> B2 for X { default unsafe fn f() -> u8 { 0 } }
impl<X: Marker> B2 for X {
    unsafe fn f() -> u8
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
pub unsafe fn blanket_spec<X>() -> u8
//@ req true;
//@ ens result == 1; //~should_fail
{ <X as B2>::f() }

fn main() {}
