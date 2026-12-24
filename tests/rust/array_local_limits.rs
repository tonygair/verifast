// A local of array type can be laid out only if its size is known to fit in an isize (see array_local_too_big.rs). Then its address is not
// null and its end is within limits. For a generic [T; N], the fact can come from the precondition.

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

// Zero-sized elements: any length fits.
unsafe fn zero_sized<const N: usize>(x: [(); N]) -> [(); N]
//@ req true;
//@ ens result == x;
{
    let a = x;
    a
}

// Without that precondition, the body still knows it: rustc lays out the locals of each instantiation, and each call that VeriFast
// sees must prove it (see array_local_too_big.rs).
unsafe fn generic_layout<T, const N: usize>(x: [T; N]) -> [T; N]
//@ req true;
//@ ens result == x;
{
    let mut a = x;
    let p = &raw mut a;
    //@ assert pointer_within_limits(p as *u8 + int_of_const(typeid(N)) * std::mem::size_of::<T>()) == true;
    a
}

unsafe fn call_small(x: [u32; 8]) -> [u32; 8]
//@ req true;
//@ ens result == x;
{
    generic_layout::<u32, 8>(x)
}

// A caller that is generic passes the condition on through its own precondition.
unsafe fn call_generic<T, const N: usize>(x: [T; N]) -> [T; N]
//@ req int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
//@ ens result == x;
{
    generic_layout::<T, N>(x)
}

// Or through a local of its own of that type (here the argument and the result).
unsafe fn call_generic_own_local<T, const N: usize>(x: [T; N]) -> [T; N]
//@ req true;
//@ ens result == x;
{
    let y = generic_layout::<T, N>(x);
    y
}

// An array of pointers or closures: its size is not known, but no caller can make it too big.
unsafe fn pointers(p: [*const u8; 2]) -> [*const u8; 2]
//@ req true;
//@ ens true;
{
    let a = p;
    a
}

unsafe fn call_pointers(p: [*const u8; 2]) -> [*const u8; 2]
//@ req true;
//@ ens true;
{
    pointers(p)
}

fn main() {}
