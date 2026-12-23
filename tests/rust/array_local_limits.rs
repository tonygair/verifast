// A local of array type lies at an address that is not null and has room for the array (see array_local_too_big.rs): for a size
// that is known to fit in an isize. Rustc lays out only such types, so a generic body can ask for it in its precondition.

#![allow(dead_code)]

unsafe fn concrete() -> u32
//@ req true;
//@ ens result == 3;
{
    let mut a = [1u32, 2, 3, 4];
    let p = &raw mut a;
    //@ assert p as usize != 0;
    //@ assert pointer_within_limits(p) == true;
    //@ assert pointer_within_limits(p as *u8 + 16) == true;
    a[2]
}

unsafe fn concrete_bytes() -> u8
//@ req true;
//@ ens result == 7;
{
    let mut a = [7u8; 3];
    let p = &raw mut a;
    //@ assert p as usize != 0;
    a[0]
}

unsafe fn generic<T, const N: usize>(x: [T; N]) -> [T; N]
//@ req int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
//@ ens result == x;
{
    let mut a = x;
    let p = &raw mut a;
    //@ assert p as usize != 0;
    //@ assert pointer_within_limits(p) == true;
    //@ assert pointer_within_limits(p as *u8 + int_of_const(typeid(N)) * std::mem::size_of::<T>()) == true;
    a
}

// Without that precondition the size of the array may not fit, and then it is not known that the end of the array is within limits.
unsafe fn generic_unknown_size<T, const N: usize>(x: [T; N]) -> [T; N]
//@ req true;
//@ ens result == x;
{
    let mut a = x;
    let p = &raw mut a;
    //@ assert pointer_within_limits(p as *u8 + int_of_const(typeid(N)) * std::mem::size_of::<T>()) == true; //~should_fail
    a
}

fn main() {}
