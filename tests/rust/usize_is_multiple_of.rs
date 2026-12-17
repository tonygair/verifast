// The spec of usize::is_multiple_of. Only 0 is a multiple of 0.

#![allow(dead_code)]

unsafe fn even(n: usize) -> bool
//@ req true;
//@ ens result == (n % 2 == 0);
//@ on_unwind_ens false;
{
    n.is_multiple_of(2)
}

unsafe fn by_zero(n: usize) -> bool
//@ req true;
//@ ens result == (n == 0);
//@ on_unwind_ens false;
{
    n.is_multiple_of(0)
}

unsafe fn large()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = usize::MAX.is_multiple_of(usize::MAX);
    //@ assert a == true;
    let b = 0usize.is_multiple_of(usize::MAX);
    //@ assert b == true;
    let c = usize::MAX.is_multiple_of(2);
    //@ assert c == false;
}

// A fn with a body that does the same has the contract of the spec too.
unsafe fn by_hand(n: usize, rhs: usize) -> bool
//@ req true;
//@ ens result == if rhs == 0 { n == 0 } else { n % rhs == 0 };
//@ on_unwind_ens false;
{
    if rhs == 0 { n == 0 } else { n % rhs == 0 }
}

unsafe fn positive_by_zero(n: usize) -> bool
//@ req 0 < n;
//@ ens result == true; //~should_fail
//@ on_unwind_ens false;
{
    n.is_multiple_of(0)
}

unsafe fn consistent(a: usize, b: usize)
//@ req true;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    a.is_multiple_of(b);
    b.is_multiple_of(a);
    a.is_multiple_of(0);
}

fn main() {}
