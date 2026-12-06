// An explicit spec on a safe required trait fn must not ask for more than safe code has: any safe code can call the fn. An impl fn
// is checked against the spec it inherits, so accepting `BadFalse` would accept a safe fn that writes to an arbitrary address.

pub struct S { x: u8 }

pub trait BadFalse {
    fn f(&self); //~should_fail
    //@ req false;
    //@ ens true;
}

// The impl fn is also checked against its own generated contract.
impl BadFalse for S {
    fn f(&self) //~should_fail
    //@ req false;
    //@ ens true;
    {
        unsafe { *(1000usize as *mut u8) = 0; }
    }
}

pub trait BadArg {
    fn g(x: usize) -> usize; //~should_fail
    //@ req thread_token(?t) &*& t == currentThread &*& x < 100;
    //@ ens thread_token(t);
}

// What safe code has: the thread token, and the ownership of the arguments.
pub unsafe trait Good<'a> {
    fn next(&mut self) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
}

fn main() {}
