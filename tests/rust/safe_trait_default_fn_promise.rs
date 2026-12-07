// An explicit spec on a safe DEFAULT method of a safe trait must follow from the generated contract, as for a required fn: safe code in
// another crate can override the method, and is not held to the spec. With `Bad` accepted, `impl Bad for X { fn f() -> usize { 1 } }`
// there would make the safe fn `g` read through an arbitrary address.

pub trait Bad {
    fn f() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 0; //~should_fail
    { 0 }
}

pub fn g<T: Bad>() -> u8
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    if T::f() != 0 {
        unsafe { *(1000usize as *const u8) }
    } else {
        0
    }
}

pub mod m {
    pub trait BadSelf {
        fn keep(&mut self) -> usize
        //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& s1 == s0; //~should_fail
        { 0 }
    }
}

// As trait_default_override.rs had it until G155. Its precondition does not give an override what `&self` does, and its postcondition
// promises more than the type.
pub trait Plain {
    fn keep(&self) -> usize //~should_fail
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 0;
    { 0 }
}

pub struct D { x: usize }

impl Plain for D {
    fn keep(&self) -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 0;
    { 0 }
}

fn plain_caller<S: Plain>(s: &S) -> usize
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t) &*& result == 0;
{
    s.keep()
}

// What the type says.
pub trait Good {
    fn next(&mut self) -> usize;

    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
    { 0 }
}

// The trait is unsafe: an `unsafe impl` promises to keep it (G152). But its precondition must still give an override what the fn's
// type says it gets, here the thread token.
pub unsafe trait UnsafeTrait {
    fn f() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 0;
    { 0 }

    fn gives_less(x: usize) -> usize //~should_fail
    //@ req true;
    //@ ens result == x;
    { x }
}

fn main() {}
