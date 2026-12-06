// `transmute::<*const T, NonNull<T>>(p)` is NonNull::new_unchecked(p): NonNull<T> is a transparent wrapper of `*const T`
// whose only invalid value is null. And `p.addr()` is the address of p.

use std::ptr::NonNull;

unsafe fn to_nonnull<T>(p: *const T) -> NonNull<T>
//@ req p as usize != 0;
//@ ens result.as_ptr() == p;
{
    unsafe { std::mem::transmute::<*const T, NonNull<T>>(p) }
}

unsafe fn to_nonnull_mut(p: *mut u8) -> NonNull<u8>
//@ req p as usize != 0;
//@ ens result.as_ptr() == p;
{
    unsafe { std::mem::transmute::<*mut u8, NonNull<u8>>(p) }
}

unsafe fn address<T>(p: *const T, q: *mut T) -> usize
//@ req p as usize == 5 &*& q as usize == 7;
//@ ens result == 12;
{
    p.addr() + q.addr()
}

unsafe fn cast_mutability<T>(p: *mut T) -> *mut T
//@ req true;
//@ ens result == p;
{
    p.cast_const().cast_mut()
}

unsafe fn cast_mutability_wrong<T>(p: *mut T, q: *mut T) -> *const T
//@ req true;
//@ ens result == q; //~should_fail
{
    p.cast_const()
}

// Null is not a valid NonNull.
unsafe fn maybe_null<T>(p: *const T) -> NonNull<T>
//@ req true;
//@ ens true;
{
    unsafe { std::mem::transmute::<*const T, NonNull<T>>(p) } //~should_fail
}

unsafe fn wrong_pointer<T>(p: *const T, q: *const T) -> NonNull<T>
//@ req p as usize != 0;
//@ ens result.as_ptr() == q; //~should_fail
{
    unsafe { std::mem::transmute::<*const T, NonNull<T>>(p) }
}

unsafe fn wrong_address<T>(p: *const T) -> usize
//@ req p as usize == 5;
//@ ens result == 6; //~should_fail
{
    p.addr()
}

fn main() {}
