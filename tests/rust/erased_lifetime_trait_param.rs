// An erased lifetime argument of a call through a trait that is a parameter of the trait (here `'a` at `Self::get`)
// is not instantiated with another lifetime whose token the caller holds (or the function lifetime): the impl that
// runs is the one for the actual trait argument, and it is checked against the trait fn's contract only at that
// argument. In a default body of the same trait, a call on Self has the trait's own parameters as its trait
// arguments, and they are passed explicitly; otherwise such a lifetime stays 'static.

pub unsafe trait Tr<'a> {
    unsafe fn get(x: usize) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);

    // A default body of the same trait: the call's 'a is the trait's 'a, whose token the caller holds.
    unsafe fn caller_a(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        Self::get(x)
    }

    // The caller holds no token for 'a, only its function lifetime token.
    unsafe fn caller(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {
        Self::get(x) //~should_fail
    }

    // The caller holds a token for another lifetime 'b only.
    unsafe fn caller_b<'b>(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qb]lifetime_token('b);
    //@ ens thread_token(t) &*& [qb]lifetime_token('b);
    {
        Self::get(x) //~should_fail
    }
}

// A default body of another trait: `Self: Tr<'a>` is a supertrait bound here, but its trait argument is not passed,
// so the call's 'a stays 'static and the call fails (incomplete, not unsound).
pub unsafe trait Sub<'a>: Tr<'a> {
    unsafe fn sub_caller(x: usize) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        Self::get(x) //~should_fail
    }
}

fn main() {}
