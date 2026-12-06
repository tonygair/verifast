// An impl fn that overrides a trait's default method with an explicit spec is checked against the contract it
// inherits from the trait (the trait fn's spec with `Self` the impl's type), and callers through the trait use
// the trait's spec.

pub unsafe trait Searcher<'a> {
    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <Self>.own(t, s0) &*& result == 0;
    {
        0
    }
}

pub struct A { x: usize }

// The same spec as the trait's.
unsafe impl<'a> Searcher<'a> for A {
    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <A>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <A>.own(t, s0) &*& result == 0;
    {
        0
    }
}

pub struct B { x: usize }

// A stronger spec: a weaker precondition (no lifetime token needed) and a stronger postcondition.
unsafe impl<'a> Searcher<'a> for B {
    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <B>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> s0 &*& <B>.own(t, s0) &*& result == 0 &*& result < 1;
    {
        0
    }
}

// Unsafe, because its spec promises more than the fn's type (see safe_trait_default_fn_promise.rs).
pub unsafe trait Plain {
    fn keep() -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 0;
    {
        0
    }
}

pub struct D { x: usize }

unsafe impl Plain for D {
    fn keep() -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 0;
    {
        0
    }
}

// A generic caller uses the trait's spec.
fn generic_caller<S: Plain>(s: &S) -> usize
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t) &*& result == 0;
{
    S::keep()
}

fn main() {}
