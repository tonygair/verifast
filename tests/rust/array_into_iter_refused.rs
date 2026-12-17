// The specs of std::array::IntoIter<usize, 2>, with direct calls: what `next` asks for, and what it gives.

use std::array::IntoIter;

unsafe fn in_order(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut it = IntoIterator::into_iter([a, b]);
    let x = it.next();
    //@ assert x == std::option::Option::Some(a);
    let y = it.next();
    //@ assert y == std::option::Option::Some(b);
    let z = it.next();
    //@ assert z == std::option::Option::None;
    let z1 = it.next();
    //@ assert z1 == std::option::Option::None;
}

unsafe fn first_twice(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut it = IntoIterator::into_iter([a, b]);
    it.next();
    let y = it.next();
    //@ assert y == std::option::Option::Some(a); //~should_fail
}

unsafe fn ends_too_early(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let mut it = IntoIterator::into_iter([a, b]);
    it.next();
    let y = it.next();
    //@ assert y == std::option::Option::None; //~should_fail
}

// The memory of the iterator could be gone.
unsafe fn no_memory(it: *mut IntoIter<usize, 2>)
//@ req thread_token(?t) &*& <std::array::IntoIter<usize, 2>>.own(t, ?v);
//@ ens thread_token(t);
{
    (*it).next(); //~should_fail
}

// Permission to read is not enough: `next` changes the iterator.
unsafe fn only_a_part(it: *mut IntoIter<usize, 2>)
//@ req thread_token(?t) &*& [1/2](*it |-> ?v) &*& <std::array::IntoIter<usize, 2>>.own(t, v);
//@ ens thread_token(t);
{
    (*it).next(); //~should_fail
}

// The bytes alone are not an iterator.
unsafe fn no_own(it: *mut IntoIter<usize, 2>)
//@ req thread_token(?t) &*& *it |-> ?v;
//@ ens thread_token(t) &*& *it |-> _;
{
    (*it).next(); //~should_fail
}

// Two copies of one iterator: only one of them can be used.
unsafe fn use_a_copy(p: *mut IntoIter<usize, 2>, q: *mut IntoIter<usize, 2>)
//@ req thread_token(?t) &*& *p |-> ?v &*& *q |-> v &*& <std::array::IntoIter<usize, 2>>.own(t, v);
//@ ens thread_token(t) &*& *p |-> ?v1 &*& <std::array::IntoIter<usize, 2>>.own(t, v1) &*& *q |-> _;
{
    (*p).next();
    (*q).next(); //~should_fail
}

// There is no spec for another type.
unsafe fn other_type(a: u8)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let _it = IntoIterator::into_iter([a, a]); //~should_fail
}

fn main() {}
