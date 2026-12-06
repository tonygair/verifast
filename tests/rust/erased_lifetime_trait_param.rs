// An erased lifetime argument of a call through a trait that is a parameter of the trait (here `'a` at `Self::get`)
// is not instantiated with another lifetime whose token the caller holds (or the function lifetime): the impl that
// runs is the one for the actual trait argument, and it is checked against the trait fn's contract only at that
// argument. Such a lifetime stays 'static.

pub unsafe trait Tr<'a> {
    unsafe fn get(x: usize) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);

    // The caller holds no token for 'a, only its function lifetime token (and, in `caller_b`, a token for 'b).
    unsafe fn caller(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {
        Self::get(x) //~should_fail
    }
}

pub unsafe trait Tr2<'a> {
    unsafe fn get(x: usize) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);

    unsafe fn caller_b<'b>(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qb]lifetime_token('b);
    //@ ens thread_token(t) &*& [qb]lifetime_token('b);
    {
        Self::get(x) //~should_fail
    }
}

fn main() {}
