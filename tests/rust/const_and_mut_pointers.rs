// `*const T` and `*mut T` are two types, with two typeids (G266, G313). When they had one typeid, a trait with two impls gave one projection two
// values, and each of the first fns was verified.
#![allow(dead_code)]

pub trait Tr<A: ?Sized> { type Out; }
pub struct P<T> { t: T }

unsafe fn plain<F: Tr<*const u8, Out = u8> + Tr<*mut u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn slice<F: Tr<*const [u8], Out = u8> + Tr<*mut [u8], Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn str_<F: Tr<*const str, Out = u8> + Tr<*mut str, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn in_struct<F: Tr<P<*const u8>, Out = u8> + Tr<P<*mut u8>, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn behind_ptr<F: Tr<*const *const u8, Out = u8> + Tr<*const *mut u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn behind_ref<'a, F: Tr<&'a *const u8, Out = u8> + Tr<&'a *mut u8, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

unsafe fn in_option<F: Tr<Option<*const u8>, Out = u8> + Tr<Option<*mut u8>, Out = u16>>()
//@ req true;
//@ ens typeid(u8) == typeid(u16); //~should_fail
{
}

// A place that holds one kind of pointer can be read as the other kind.

unsafe fn read_both(p: *mut *mut u8) -> *const u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *(p as *const *const u8)
}

unsafe fn get<T: Copy>(p: *const T) -> T
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *p
}

unsafe fn generic(p: *mut *mut u8) -> *const u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
//@ on_unwind_ens false;
{
    get::<*const u8>(p as *const *const u8)
}

unsafe fn step(p: *mut *mut u8) -> *const *const u8
//@ req p[..2] |-> ?vs;
//@ ens p[..2] |-> vs &*& result == (p + 1) as *const *const u8;
//@ on_unwind_ens false;
{
    (p as *const *const u8).add(1)
}

/*@

lem sizes()
    req true;
    ens std::mem::size_of::<*const u8>() == std::mem::size_of::<*mut u8>() &*& std::mem::align_of::<*const u8>() == std::mem::align_of::<*mut u8>();
{}

@*/

fn main() {}
