// Bounds on traits with associated types that G133 does not refuse (see merged_projections_raw_ptr.rs).

#![allow(dead_code)]

use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;
use std::ops::Deref;

pub trait Tr { type A; }

unsafe fn learn8<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{}

unsafe fn learn16<F: Tr<A = u16>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u16);
{}

pub struct W<T> { t: T }

// VeriFast tells these apart.
impl Tr for *const u8 { type A = u8; }
impl Tr for *mut u16 { type A = u16; }
impl Tr for u8 { type A = u8; }
impl Tr for u16 { type A = u16; }
impl Tr for &'static u8 { type A = u8; }
impl Tr for &'static mut u8 { type A = u16; }
impl<T> Tr for [T] { type A = u8; }

unsafe fn told_apart()
//@ req true;
//@ ens true;
{
    learn8::<*const u8>();
    learn16::<*mut u16>();
    learn8::<u8>();
    learn16::<u16>();
    learn8::<&'static u8>();
    learn16::<&'static mut u8>();
}

// VeriFast does not tell i8 and UnsafeCell<i8> apart; the projection has the meaning that it has for i8.
impl Tr for i8 { type A = u8; }
impl Tr for UnsafeCell<i8> { type A = u16; }
impl Tr for ManuallyDrop<i8> { type A = u16; }

unsafe fn without_wrapper()
//@ req true;
//@ ens true;
{
    learn8::<i8>();
}

// i16 does not implement Tr.
impl Tr for UnsafeCell<i16> { type A = u8; }

unsafe fn only_wrapper()
//@ req true;
//@ ens true;
{
    learn8::<UnsafeCell<i16>>(); //~should_fail (G284: a call with an UnsafeCell in its generic arguments is refused)
}

// VeriFast does not tell some of these apart, but they use the same impl.
impl<T> Tr for W<T> { type A = u8; }

unsafe fn same_impl<T>()
//@ req true;
//@ ens typeid(<W<T> as Tr>::A) == typeid(u8);
{
    learn8::<W<T>>();
    learn8::<W<*const T>>();
    learn8::<W<*mut T>>();
    learn8::<W<ManuallyDrop<W<u32>>>>();
    learn8::<W<u32>>();
    learn8::<W<fn(u8) -> u8>>();
    learn8::<W<()>>();
    learn8::<W<UnsafeCell<u32>>>(); //~should_fail (G284: a call with an UnsafeCell in its generic arguments is refused)
}

// The bound follows from the fn's own.
unsafe fn pass<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
    learn8::<F>();
}

unsafe fn pass_twice<F: Tr<A = u8>>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
    pass::<F>();
}

unsafe fn two_levels()
//@ req true;
//@ ens true;
{
    pass_twice::<*const u8>();
    pass_twice::<W<*const u8>>();
}

pub trait Sub: Tr<A = u8> {}
impl Sub for *const u8 {}

unsafe fn pass_super<F: Sub>()
//@ req true;
//@ ens typeid(<F as Tr>::A) == typeid(u8);
{
    pass::<F>();
}

unsafe fn supertrait()
//@ req true;
//@ ens true;
{
    pass_super::<*const u8>();
}

// The standard library's traits
unsafe fn iterate<I: Iterator<Item = X>, X>()
//@ req true;
//@ ens typeid(<I as std::iter::Iterator>::Item) == typeid(X);
{}

unsafe fn into_iterate<I: IntoIterator>()
//@ req true;
//@ ens true;
{}

unsafe fn iterators<'a, T: 'a, I: Iterator<Item = T>>()
//@ req true;
//@ ens true;
{
    iterate::<I, T>();
    into_iterate::<I>();
    into_iterate::<std::slice::Iter<'a, *const T>>();
    into_iterate::<Vec<*mut T>>();
    into_iterate::<Result<(), u8>>();
    into_iterate::<Option<UnsafeCell<u8>>>(); //~should_fail (G284: a call with an UnsafeCell in its generic arguments is refused)
}

unsafe fn compare<T, F: FnMut(&T, &T) -> bool>()
//@ req true;
//@ ens true;
{}

unsafe fn pass_compare<T, F: FnMut(&T, &T) -> bool>()
//@ req true;
//@ ens true;
{
    compare::<T, F>();
}

unsafe fn pass_ref<F: Fn(u8) -> bool>()
//@ req true;
//@ ens true;
{
    call::<F>();
    call::<&F>();
}

unsafe fn call<F: FnOnce(u8) -> bool>()
//@ req true;
//@ ens true;
{}

// ManuallyDrop<Box<T>> implements Deref too, with another Target.
unsafe fn deref<P: Deref>()
//@ req true;
//@ ens true;
{}

unsafe fn smart_pointers<T>()
//@ req true;
//@ ens true;
{
    deref::<Box<T>>();
    deref::<Vec<*const T>>();
    deref::<Box<UnsafeCell<T>>>(); //~should_fail (G284: a call with an UnsafeCell in its generic arguments is refused)
}

// A trait with a lifetime parameter, and a generic associated type
pub trait Find<'a> { type A; }
pub trait Pat { type S<'a>: Find<'a, A = u8>; }
pub struct CharFinder<'a> { s: &'a u8 }
impl<'a> Find<'a> for CharFinder<'a> { type A = u8; }
impl Pat for char { type S<'a> = CharFinder<'a>; }
impl<F: FnMut(char) -> bool> Pat for W<F> { type S<'a> = CharFinder<'a>; }
impl<'b, P: Pat> Pat for &'b P { type S<'a> = P::S<'a>; }

unsafe fn find<P: Pat>()
//@ req true;
//@ ens true;
{}

unsafe fn patterns<'b, P: Pat + 'b>()
//@ req true;
//@ ens true;
{
    find::<char>();
    find::<P>();
    find::<&'b P>();
    find::<&'b char>();
}

fn main() {}
