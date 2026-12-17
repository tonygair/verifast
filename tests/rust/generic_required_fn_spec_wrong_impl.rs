// As generic_required_fn_spec.rs; the impl does not do what the trait fn's spec says.

#![allow(dead_code)]

trait Pick {
    unsafe fn pick<A, B>(a: *const A, a1: *const A, b: *const B) -> *const A;
    //@ req true;
    //@ ens result == a; //~should_fail
}

struct S {}

impl Pick for S {
    unsafe fn pick<X, Y>(_a: *const X, a1: *const X, _b: *const Y) -> *const X
    //@ req true;
    //@ ens result == a1;
    {
        a1
    }
}

unsafe fn generic_caller<T: Pick>(p: *const u8, q: *const u8, r: *const usize) -> *const u8
//@ req true;
//@ ens result == p;
{
    T::pick(p, q, r)
}

fn main() {}
