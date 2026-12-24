// Ch28 C1: the ownership of a value of a type that rustc proves Copy from the fn's bounds can be duplicated (own_Copy_dup).
#![allow(dead_code)]

fn consume<T>(x: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x);
//@ ens thread_token(t);
{
}

// A type parameter with a Copy bound: v is used twice.
fn twice<T: Copy>(v: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t);
{
    //@ own_Copy_dup::<T>(t, v);
    consume(v);
    //@ own_Copy_dup::<T>(t, v);
    consume(v);
    consume(v);
}

// Copy through a supertrait.
trait Num: Copy {
    type Bits: Copy;
    fn bits(self) -> Self::Bits;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& < <Self as Num>::Bits>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

fn twice_super<T: Num>(v: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t);
{
    //@ own_Copy_dup::<T>(t, v);
    let b = v.bits();
    consume(v);
    // A projection whose Copy comes from the associated type's bound.
    //@ own_Copy_dup::< <T as Num>::Bits>(t, b);
    consume(b);
    consume(b);
}

// A tuple of a Copy type parameter is Copy too.
fn tuple<T: Copy>(v: (T, T))
//@ req thread_token(?t) &*& t == currentThread &*& <(T, T)>.own(t, v);
//@ ens thread_token(t);
{
    //@ own_Copy_dup::<(T, T)>(t, v);
    consume(v);
    consume(v);
}

impl Num for u32 {
    type Bits = u32;
    fn bits(self) -> u32
    //@ req thread_token(?t) &*& t == currentThread &*& <u32>.own(t, self);
    //@ ens thread_token(t) &*& <u32>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self
    }
}

// A verified caller with a concrete type: nothing to prove for the fact.
fn caller(a: u8, b: u32)
//@ req thread_token(?t) &*& t == currentThread &*& <u8>.own(t, a) &*& <u32>.own(t, b);
//@ ens thread_token(t);
{
    twice(a);
    twice_super(b);
}

fn main() {}
