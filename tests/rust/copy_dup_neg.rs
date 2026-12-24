// Ch28 C1, must-fail cases: without a Copy bound that rustc proves, there is no is_Copy fact, so own_Copy_dup cannot be used.
// Each marked line must be refused (each was checked to fail for its stated reason with its marker removed).
#![allow(dead_code)]

fn consume<T>(x: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x);
//@ ens thread_token(t);
{
}

// Clone is not Copy.
fn clone_only<T: Clone>(v: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t);
{
    //@ own_Copy_dup::<T>(t, v); //~should_fail
    consume(v);
}

// A lemma gets no fact: its type arguments need not be those of a real instantiation.
/*@
lem lemma_dup<T>(t: thread_id_t, v: T)
    req <T>.own(t, v);
    ens <T>.own(t, v) &*& <T>.own(t, v);
{
    own_Copy_dup::<T>(t, v); //~should_fail
}
@*/

// The fact is about the bounded type only: T: Copy says nothing about U.
fn other_param<T: Copy, U>(v: T, u: U)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v) &*& <U>.own(t, u);
//@ ens thread_token(t);
{
    //@ own_Copy_dup::<U>(t, u); //~should_fail
    consume(u);
    consume(v);
}

// A Copy-bounded fn's verified caller with a non-Copy type cannot exist (rustc), and the fact is not in the contract, so nothing
// is asked of it; but the fact does not leak into the caller either.
fn caller_no_fact<T>(v: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t);
{
    //@ assert is_Copy(typeid(T)) == true; //~should_fail
    consume(v);
}

fn main() {}
