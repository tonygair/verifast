// SOUNDNESS (G378). rustc does not check that the sizes of a `transmute_unchecked` are equal. If they differ, it is undefined behavior. VeriFast took it for a cast.
#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]
use std::intrinsics::transmute_unchecked;
use std::mem::ManuallyDrop;

// A safe fn
pub fn widen(x: u8) -> u64 {
    unsafe { transmute_unchecked::<u8, u64>(x) } //~should_fail
}

unsafe fn narrow(x: u64) -> u8
//@ req x == 5;
//@ ens result == 5;
{
    transmute_unchecked::<u64, u8>(x) //~should_fail
}

unsafe fn bool_to_u32(x: bool) -> u32
//@ req true;
//@ ens true;
{
    transmute_unchecked::<bool, u32>(x) //~should_fail
}

unsafe fn pointer_to_u128<T>(x: *const T) -> u128
//@ req true;
//@ ens true;
{
    transmute_unchecked::<*const T, u128>(x) //~should_fail
}

unsafe fn inside_arrays(x: [u8; 2]) -> [u16; 2]
//@ req true;
//@ ens true;
{
    transmute_unchecked::<[u8; 2], [u16; 2]>(x) //~should_fail
}

// Equal sizes

unsafe fn same_size(x: u8) -> i8
//@ req x == 5;
//@ ens result == 5;
{
    transmute_unchecked::<u8, i8>(x)
}

unsafe fn generic_pointer<T>(x: *const T) -> usize
//@ req true;
//@ ens result == x as usize;
{
    transmute_unchecked::<*const T, usize>(x)
}

unsafe fn pointers<T, U>(x: *const T) -> *const U
//@ req true;
//@ ens result == x as *U;
{
    transmute_unchecked::<*const T, *const U>(x)
}

// As in std. VeriFast doesn't know the size of T, but it is the same type.
unsafe fn generic<T>(x: ManuallyDrop<T>) -> T
//@ req true;
//@ ens true;
{
    transmute_unchecked::<ManuallyDrop<T>, T>(x)
}

fn main() {}
