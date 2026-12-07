// More ways to give one projection two meanings (G133; see merged_projections_raw_ptr.rs). Without the lines that should fail, each
// of the fns boom() below would be verified.

#![allow(dead_code)]

use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

pub trait Tr { type A; }

unsafe fn learn8<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{}

unsafe fn learn16<F: Tr<A = u16>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u16);
{}

/*@
lem contradiction()
    req typeid(u8) == typeid(u16);
    ens false;
{
    assert std::mem::size_of::<u8>() == std::mem::size_of::<u16>();
}
@*/

pub struct W<T> { t: T }

mod manually_drop {
    use super::*;
    pub struct S { x: u8 }
    impl Tr for S { type A = u8; }
    impl Tr for ManuallyDrop<S> { type A = u16; }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        learn8::<S>();
        learn16::<ManuallyDrop<S>>(); //~should_fail
        //@ contradiction();
    }
}

mod nested {
    use super::*;
    impl Tr for W<*const u8> { type A = u8; }
    impl Tr for W<*mut u8> { type A = u16; }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        learn8::<W<*const u8>>(); //~should_fail
        learn16::<W<*mut u8>>();
        //@ contradiction();
    }
    impl Tr for Vec<*const u8> { type A = u8; }
    impl Tr for Vec<*mut u8> { type A = u16; }
    unsafe fn boom_vec()
    //@ req true;
    //@ ens false;
    {
        learn16::<Vec<*mut u8>>(); //~should_fail
        learn8::<Vec<*const u8>>();
        //@ contradiction();
    }
    impl Tr for &'static *const u8 { type A = u8; }
    impl Tr for &'static *mut u8 { type A = u16; }
    unsafe fn boom_ref()
    //@ req true;
    //@ ens false;
    {
        learn8::<&'static *const u8>/*@::<&'static *u8>@*/(); //~should_fail
        learn16::<&'static *mut u8>/*@::<&'static *u8>@*/();
        //@ contradiction();
    }
    impl Tr for W<UnsafeCell<*const u16>> { type A = u8; }
    impl Tr for W<*mut u16> { type A = u16; }
    unsafe fn boom_both()
    //@ req true;
    //@ ens false;
    {
        learn16::<W<*mut u16>>();
        learn8::<W<UnsafeCell<*const u16>>>(); //~should_fail
        //@ contradiction();
    }
}

// The equality is passed on by generic fns.
mod two_levels {
    use super::*;
    impl Tr for *const u8 { type A = u8; }
    impl Tr for *mut u8 { type A = u16; }
    unsafe fn pass8<F: Tr<A = u8>>()
    //@ req true;
    //@ ens typeid(<F as Tr>::A) == typeid(u8);
    { learn8::<F>(); }
    unsafe fn pass16<F: Tr<A = u16>>()
    //@ req true;
    //@ ens typeid(<F as Tr>::A) == typeid(u16);
    { learn16::<F>(); }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        pass8::<*const u8>(); //~should_fail
        pass16::<*mut u8>();
        //@ contradiction();
    }

    impl<T> Tr for (T, *const T) { type A = u8; }
    impl<T> Tr for (T, *mut T) { type A = u16; }
    unsafe fn generic8<T>()
    //@ req true;
    //@ ens typeid(<(T, *T) as Tr>::A) == typeid(u8);
    { learn8::<(T, *const T)>(); } //~should_fail
    unsafe fn generic16<T>()
    //@ req true;
    //@ ens typeid(<(T, *T) as Tr>::A) == typeid(u16);
    { learn16::<(T, *mut T)>(); } //~should_fail
}

// A supertrait bound implies the equality.
mod supertrait {
    use super::*;
    impl Tr for *const u32 { type A = u8; }
    impl Tr for *mut u32 { type A = u16; }
    pub trait Sub8: Tr<A = u8> {}
    pub trait Sub16: Tr<A = u16> {}
    impl Sub8 for *const u32 {}
    impl Sub16 for *mut u32 {}
    unsafe fn pass8<F: Sub8>()
    //@ req true;
    //@ ens typeid(<F as Tr>::A) == typeid(u8);
    { learn8::<F>(); }
    unsafe fn pass16<F: Sub16>()
    //@ req true;
    //@ ens typeid(<F as Tr>::A) == typeid(u16);
    { learn16::<F>(); }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        pass8::<*const u32>(); //~should_fail
        pass16::<*mut u32>();
        //@ contradiction();
    }
}

// The bound of an associated type implies the equality.
mod assoc_type_bound {
    use super::*;
    //@ pred fact<F, X>() = typeid(<F as Tr>::A) == typeid(X);
    impl Tr for *const u64 { type A = u8; }
    impl Tr for *mut u64 { type A = u16; }
    pub trait Has8 { type B: Tr<A = u8>; }
    pub trait Has16 { type B: Tr<A = u16>; }
    pub struct Z;
    impl Has8 for Z { type B = *const u64; }
    impl Has16 for Z { type B = *mut u64; }
    unsafe fn learn<F: Tr<A = X>, X>()
    //@ req true;
    //@ ens fact::<F, X>();
    //@ on_unwind_ens false;
    {
        //@ close fact::<F, X>();
    }
    unsafe fn pass8<F: Has8>()
    //@ req true;
    //@ ens fact::< <F as Has8>::B, u8>();
    //@ on_unwind_ens false;
    { learn::<F::B, u8>(); }
    unsafe fn pass16<F: Has16>()
    //@ req true;
    //@ ens fact::< <F as Has16>::B, u16>();
    //@ on_unwind_ens false;
    { learn::<F::B, u16>(); }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        pass8::<Z>(); //~should_fail
        pass16::<Z>();
        //@ open fact::<*const u64, u8>();
        //@ open fact::<*mut u64, u16>();
        //@ contradiction();
    }
}

// The where-clauses of an impl block
mod impl_block {
    use super::*;
    impl Tr for *const i8 { type A = u8; }
    impl Tr for *mut i8 { type A = u16; }
    pub struct P<F> { f: F }
    impl<F: Tr<A = u8>> P<F> {
        unsafe fn learn8()
        //@ req true;
        //@ ens typeid(<F as Tr>::A) == typeid(u8);
        {}
    }
    pub struct Q<F> { f: F }
    impl<F: Tr<A = u16>> Q<F> {
        unsafe fn learn16()
        //@ req true;
        //@ ens typeid(<F as Tr>::A) == typeid(u16);
        {}
    }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        P::<*const i8>::learn8(); //~should_fail
        Q::<*mut i8>::learn16();
        //@ contradiction();
    }
}

// The merged type is in the right-hand side of the equality.
mod right_hand_side {
    use super::*;
    impl Tr for *const i16 { type A = u8; }
    impl Tr for *mut i16 { type A = u16; }
    pub struct S8;
    pub struct S16;
    impl Tr for S8 { type A = u8; }
    impl Tr for S16 { type A = u16; }
    unsafe fn same<G: Tr<A = <H as Tr>::A>, H: Tr>()
    //@ req true;
    //@ ens typeid(<G as Tr>::A) == typeid(<H as Tr>::A);
    {}
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        same::<S8, *const i16>(); //~should_fail
        same::<S16, *mut i16>();
        //@ contradiction();
    }
}

// The associated type of an impl is itself a projection.
mod projection_of_projection {
    use super::*;
    impl Tr for *const i32 { type A = u8; }
    impl Tr for *mut i32 { type A = u16; }
    pub struct V<T> { t: T }
    impl<T: Tr> Tr for V<T> { type A = <T as Tr>::A; }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        learn8::<V<*const i32>>(); //~should_fail
        learn16::<V<*mut i32>>();
        //@ contradiction();
    }
    pub struct U<T> { t: T }
    impl<R, T: Tr<A = R>> Tr for U<T> { type A = R; }
    unsafe fn boom2()
    //@ req true;
    //@ ens false;
    {
        learn8::<U<*const i32>>(); //~should_fail
        learn16::<U<*mut i32>>();
        //@ contradiction();
    }
}

// A type parameter that occurs twice: VeriFast does not tell D<*const u8, *mut u8> apart from D<*const u8, *const u8>.
mod param_twice {
    use super::*;
    pub struct D<X, Y> { x: X, y: Y }
    impl<T> Tr for D<T, T> { type A = u8; }
    impl Tr for D<*const u8, *mut u8> { type A = u16; }
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        learn16::<D<*const u8, *mut u8>>(); //~should_fail
        learn8::<D<*const u8, *const u8>>();
        //@ contradiction();
    }
}

// VeriFast does not tell any two fn pointer types apart.
mod fn_ptrs {
    use super::*;
    unsafe fn call8<F: FnOnce() -> u8>()
    //@ req true;
    //@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u8);
    {}
    unsafe fn call16<F: FnOnce() -> u16>()
    //@ req true;
    //@ ens typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u16);
    {}
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        call8::<fn() -> u8>(); //~should_fail
        call16::<fn() -> u16>();
        //@ contradiction();
    }
    // One impl for several of them
    pub trait Ret<X> { type A; }
    impl<R, X> Ret<X> for fn() -> R { type A = R; }
    unsafe fn ret8<F: Ret<bool, A = u8>>()
    //@ req true;
    //@ ens typeid(<F as Ret<bool>>::A) == typeid(u8);
    {}
    unsafe fn ret16<F: Ret<bool, A = u16>>()
    //@ req true;
    //@ ens typeid(<F as Ret<bool>>::A) == typeid(u16);
    {}
    unsafe fn boom_one_impl()
    //@ req true;
    //@ ens false;
    {
        ret8::<fn() -> u8>(); //~should_fail
        ret16::<fn() -> u16>();
        //@ contradiction();
    }
}

// A generic associated type, and a higher-ranked bound. (The translator does not support equalities for these.)
mod gat {
    use super::*;
    pub trait Gat { type A<'a>; }
    impl Gat for *const u8 { type A<'a> = &'a u8; }
    impl Gat for *mut u8 { type A<'a> = &'a u16; }
    unsafe fn gat<F: Gat>()
    //@ req true;
    //@ ens true;
    {}
    unsafe fn use_gat()
    //@ req true;
    //@ ens true;
    { gat::<*const u8>(); } //~should_fail

    pub trait Lft<'a> { type A; }
    impl<'a> Lft<'a> for *const u8 { type A = u8; }
    impl<'a> Lft<'a> for *mut u8 { type A = u16; }
    unsafe fn lft<F: for<'a> Lft<'a>>()
    //@ req true;
    //@ ens true;
    {}
    unsafe fn use_lft()
    //@ req true;
    //@ ens true;
    { lft::<*const u8>(); } //~should_fail
}

// The bounds on the type parameters of a struct
mod struct_bound {
    use super::*;
    impl Tr for *const bool { type A = u8; }
    impl Tr for *mut bool { type A = u16; }
    pub struct S<F: Tr> { f: F, a: <F as Tr>::A }
    unsafe fn size8() -> usize
    //@ req true;
    //@ ens true;
    { std::mem::size_of::<S<*const bool>>() } //~should_fail

    // In a field, and in an associated type
    pub struct Outer { s: S<*mut bool> }
    unsafe fn size_outer() -> usize
    //@ req true;
    //@ ens true;
    { std::mem::size_of::<Outer>() } //~should_fail
    pub trait Has { type B; }
    pub struct Z;
    impl Has for Z { type B = S<*mut bool>; }
    unsafe fn has<H: Has>()
    //@ req true;
    //@ ens true;
    {}
    unsafe fn use_has()
    //@ req true;
    //@ ens true;
    { has::<Z>(); } //~should_fail
}

// The fn of an impl has a where-clause that the trait's fn does not have. It follows from the trait fn's where-clause, by way of an
// impl that a caller through the trait does not see.
mod impl_fn_clause {
    use super::*;
    pub trait Mark {}
    impl Mark for *const char {}
    pub trait Tr2 { type A; }
    impl<F: Mark> Tr2 for F { type A = u8; }
    impl Tr2 for *mut char { type A = u16; }
    pub trait Learn {
        unsafe fn learn<F: Mark>();
        //@ req true;
        //@ ens typeid(<F as Tr2>::A) == typeid(u8);
    }
    pub struct Z;
    impl Learn for Z {
        unsafe fn learn<F: Mark + Tr2<A = u8>>() //~should_fail
        //@ req true;
        //@ ens typeid(<F as Tr2>::A) == typeid(u8);
        {}
    }
    unsafe fn pass<L: Learn>()
    //@ req true;
    //@ ens typeid(<*const char as Tr2>::A) == typeid(u8);
    { L::learn::<*const char>(); }
    unsafe fn learn16<F: Tr2<A = u16>>()
    //@ req true;
    //@ ens typeid(<F as Tr2>::A) == typeid(u16);
    {}
    unsafe fn boom()
    //@ req true;
    //@ ens false;
    {
        pass::<Z>();
        learn16::<*mut char>(); //~should_fail
        //@ contradiction();
    }
}

// VeriFast's projection types do not include the trait's const arguments.
mod const_arg {
    pub trait Num<const N: usize> { type A; }
    impl<const N: usize> Num<N> for u8 { type A = [u8; N]; }
    unsafe fn f<F: Num<1>>()
    //@ req true;
    //@ ens true;
    {}
    unsafe fn use_f()
    //@ req true;
    //@ ens true;
    { f::<u8>(); } //~should_fail
}

fn main() {}
