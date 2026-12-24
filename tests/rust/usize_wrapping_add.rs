// usize::wrapping_add (bin/rust/std/lib.rsspec): the sum when it fits, the sum less usize::MAX + 1 when it does not.
#![allow(dead_code)]

unsafe fn in_range(a: usize, b: usize) -> usize
//@ req a + b <= usize::MAX;
//@ ens result == a + b;
{
    a.wrapping_add(b)
}

unsafe fn wraps(a: usize, b: usize) -> usize
//@ req a + b > usize::MAX;
//@ ens result == a + b - usize::MAX - 1 &*& result < a &*& result < b;
{
    a.wrapping_add(b)
}

unsafe fn max_plus_two() -> usize
//@ req true;
//@ ens result == 1;
{
    usize::MAX.wrapping_add(2)
}

// The result is always a usize: what the wrap gives, and nothing else.
unsafe fn in_limits(a: usize, b: usize) -> usize
//@ req true;
//@ ens 0 <= result &*& result <= usize::MAX;
{
    a.wrapping_add(b)
}

// Must fail: without the bound, the result is not the mathematical sum.
unsafe fn not_the_sum(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == a + b; //~should_fail
{
    a.wrapping_add(b)
}

// Must fail: when the sum does not fit, the result is not usize::MAX (no saturation).
unsafe fn not_saturating(a: usize, b: usize) -> usize
//@ req a + b > usize::MAX;
//@ ens result == usize::MAX; //~should_fail
{
    a.wrapping_add(b)
}

// Must fail: the inverse of wrapping_sub only up to the wrap, not exactly 0 for a == 0 and b > 0.
unsafe fn not_zero(b: usize) -> usize
//@ req 0 < b;
//@ ens result == 0; //~should_fail
{
    0usize.wrapping_add(b)
}

fn main() {}
