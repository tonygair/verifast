// As transmute_validity.rs (G259). Before, these were refused too, but only because VeriFast does not support a cast to these types.
#![allow(dead_code, mutable_transmutes)]
use std::num::NonZero;
use std::ptr::NonNull;

unsafe fn raw_ptr_to_ref<'a>(p: *const u8) -> &'a u8
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const u8, &'a u8>(p) //~should_fail
}

unsafe fn raw_ptr_to_mut_ref<'a>(p: *mut u8) -> &'a mut u8
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*mut u8, &'a mut u8>(p) //~should_fail
}

unsafe fn ref_to_aligned<'a>(p: &'a u8) -> &'a u16
//@ req true;
//@ ens true;
{
    std::mem::transmute::<&'a u8, &'a u16>(p) //~should_fail
}

unsafe fn ref_to_mut<'a>(p: &'a u8) -> &'a mut u8
//@ req true;
//@ ens true;
{
    std::mem::transmute::<&'a u8, &'a mut u8>(p) //~should_fail
}

unsafe fn raw_ptr_to_nonnull(p: *const u8) -> NonNull<u8>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<*const u8, NonNull<u8>>(p) //~should_fail
}

unsafe fn usize_to_nonzero(a: usize) -> NonZero<usize>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<usize, NonZero<usize>>(a) //~should_fail
}

unsafe fn u8_to_bool(a: u8) -> bool
//@ req true;
//@ ens true;
{
    std::mem::transmute::<u8, bool>(a) //~should_fail
}

enum C { A, B }

unsafe fn u8_to_enum(a: u8) -> C
//@ req true;
//@ ens true;
{
    std::mem::transmute::<u8, C>(a) //~should_fail
}

struct S<T> { x: T }

unsafe fn ref_in_struct<'a>(a: S<*const u8>) -> S<&'a u8>
//@ req true;
//@ ens true;
{
    std::mem::transmute::<S<*const u8>, S<&'a u8>>(a) //~should_fail
}

unsafe fn ref_in_tuple<'a>(a: (*const u8, usize)) -> (&'a u8, usize)
//@ req true;
//@ ens true;
{
    std::mem::transmute::<(*const u8, usize), (&'a u8, usize)>(a) //~should_fail
}

fn main() {}
