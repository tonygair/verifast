// An explicit spec on a required trait fn that has type parameters of its own. The impls are checked against it, and
// generic code relies on it.

#![allow(dead_code)]

trait Store {
    unsafe fn store<F>(f: F, p: *mut F);
    //@ req *p |-> _;
    //@ ens *p |-> f;

    unsafe fn pick<'a, A, B>(a: *const A, b: *const B, r: &'a u8) -> *const A;
    //@ req true;
    //@ ens result == a;
}

struct S {}

impl Store for S {
    // The type parameters have other names than in the trait.
    unsafe fn store<G>(g: G, q: *mut G)
    //@ req *q |-> _;
    //@ ens *q |-> g;
    {
        q.write(g);
    }

    // The same names, swapped.
    unsafe fn pick<'b, B, A>(a: *const B, _b: *const A, _r: &'b u8) -> *const B
    //@ req true;
    //@ ens result == a;
    {
        a
    }
}

unsafe fn generic_caller<T: Store>(p: *mut u8, q: *mut usize)
//@ req *p |-> _ &*& *q |-> _;
//@ ens *p |-> 5 &*& *q |-> 7;
{
    T::store(5u8, p);
    T::store(7usize, q);
}

unsafe fn wrong_caller<T: Store>(p: *mut u8)
//@ req *p |-> _;
//@ ens *p |-> 6; //~should_fail
{
    T::store(5u8, p);
}

// A trait with a type parameter, besides the fn's own.
trait Convert<A> {
    unsafe fn convert<B>(a: A, b: B, p: *mut A, q: *mut B);
    //@ req *p |-> _ &*& *q |-> _;
    //@ ens *p |-> a &*& *q |-> b;
}

impl Convert<u8> for S {
    unsafe fn convert<C>(a: u8, c: C, p: *mut u8, q: *mut C)
    //@ req *p |-> _ &*& *q |-> _;
    //@ ens *p |-> a &*& *q |-> c;
    {
        p.write(a);
        q.write(c);
    }
}

unsafe fn generic_converter<T: Convert<u8>>(p: *mut u8, q: *mut usize)
//@ req *p |-> _ &*& *q |-> _;
//@ ens *p |-> 1 &*& *q |-> 2;
{
    T::convert(1, 2usize, p, q);
}

fn main() {}
