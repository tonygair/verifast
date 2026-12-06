// Several impls of one trait for a type parameter (see specialized_impls.rs), where the trait fn has a contract. Generic
// code relies on it, whichever impl is chosen, so the fn of each impl is checked against it.

#![feature(specialization)]
#![allow(dead_code)]
#![allow(incomplete_features)]

trait Special {}

trait Zero {
    unsafe fn zero() -> u8;
    //@ req true;
    //@ ens result == 0; //~should_fail
}

impl<T> Zero for T {
    default unsafe fn zero() -> u8
    //@ req true;
    //@ ens result == 0;
    {
        0
    }
}

impl<T: Special> Zero for T {
    unsafe fn zero() -> u8
    //@ req true;
    //@ ens result == 1;
    {
        1
    }
}

unsafe fn generic_caller<T: Zero>() -> u8
//@ req true;
//@ ens result == 0;
{
    T::zero()
}

fn main() {}
