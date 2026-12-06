// A loop invariant in the body of a `while let` loop, after the pattern binding.
// The binding stays usable after the invariant; at the invariant it is constrained only by what the
// invariant says about it.

unsafe fn pick(i: usize, n: usize) -> Option<usize>
//@ req true;
//@ ens result == if i < n { std::option::Option::Some(i) } else { std::option::Option::None };
//@ on_unwind_ens false;
{
    if i < n { Some(i) } else { None }
}

unsafe fn last(n: usize) -> usize
//@ req 0 < n;
//@ ens result == n - 1;
//@ on_unwind_ens false;
{
    let mut i = 0;
    let mut s = 0;
    while let Some(a) = pick(i, n) {
        //@ inv i < n &*& a == i &*& (i == 0 || s == i - 1);
        s = a;
        i = i + 1;
    }
    s
}

unsafe fn wrong_inv(n: usize) -> usize
//@ req 0 < n;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    let mut s = 0;
    while let Some(a) = pick(i, n) {
        //@ inv i < n &*& a == i + 1; //~should_fail
        s = a;
        i = i + 1;
    }
    s
}

unsafe fn sum(n: usize) -> usize
//@ req n <= 1000;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    let mut s = 0;
    while let Some(a) = pick(i, n) {
        //@ inv i < n &*& a == i &*& s <= i * 1000;
        s = s + a;
        i = i + 1;
    }
    s
}

unsafe fn binding_unconstrained(n: usize) -> usize
//@ req 0 < n;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    let mut s = 0;
    while let Some(a) = pick(i, n) {
        //@ inv i < n;
        //@ assert a == i; //~should_fail
        s = a;
        i = i + 1;
    }
    s
}

// An invariant cannot name the compiler's temporaries for the range of a `for` loop, so they are still
// reported as leaked (a loop spec frames them out instead).
unsafe fn for_inv_leaks_temporaries(a: usize, b: usize) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut s = 0;
    for i in a..b {
        //@ inv iter |-> ?r; //~should_fail
        s = i;
    }
    s
}

fn main() {}
