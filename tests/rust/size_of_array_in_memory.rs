// size_of_array_in_memory: the size of a [T; N] that is in memory, also where [T; N] is a type parameter of a lemma.

#![allow(dead_code)]

// View an array as its elements and back, through its bytes (its elements can be uninitialized).
unsafe fn round_trip<T>(p: *mut [T; 48])
//@ req *p |-> _;
//@ ens *p |-> _;
{
    //@ size_of_array_in_memory::<T, 48>(p);
    //@ to_u8s_::<[T; 48]>(p);
    //@ from_u8s_::<[T; 48]>(p);
    //@ Array__to_array_::<T, 48>(p);
    //@ array__to_u8s_::<T>(p as *T, 48);
    //@ from_u8s_::<[T; 48]>(p);
}

unsafe fn wrong_length<T>(p: *mut [T; 48])
//@ req *p |-> _ &*& 0 < std::mem::size_of::<T>();
//@ ens *p |-> _;
{
    //@ size_of_array_in_memory::<T, 48>(p);
    //@ assert size_of_tparam::<[T; 48]>() == 47 * std::mem::size_of::<T>(); //~should_fail
}

// Without an array in memory there is no fact.
unsafe fn no_array<T>(p: *mut [T; 48])
//@ req true;
//@ ens true;
{
    //@ size_of_array_in_memory::<T, 48>(p); //~should_fail
}

// In particular not for an array that is too big to exist: its size would be more than isize::MAX.
unsafe fn too_big(p: *mut u8)
//@ req *p |-> _;
//@ ens *p |-> _;
{
    //@ size_of_array_in_memory::<u64, 9223372036854775807>(p as *[u64; 9223372036854775807]); //~should_fail
}

// The fact is not contradictory.
unsafe fn consistent<T>(p: *mut [T; 48])
//@ req *p |-> _;
//@ ens *p |-> _;
{
    //@ size_of_array_in_memory::<T, 48>(p);
    //@ assert false; //~should_fail
}

/*@
// No fact for a length below zero, which only ghost code can mention.
lem negative<T, N>(p: *[T; N])
    req *p |-?-> _ &*& int_of_const(typeid(N)) < 0;
    ens *p |-?-> _;
{
    size_of_array_in_memory::<T, N>(p); //~should_fail
}

// The same for an array that is made from 8 bytes.
lem negative_from_bytes<N>(p: *u8)
    req p[..8] |-?-> _ &*& int_of_const(typeid(N)) < 0 &*& p as usize % std::mem::align_of::<[u8; N]>() == 0 &*& size_of_tparam::<[u8; N]>() == 8;
    ens false;
{
    from_u8s_::<[u8; N]>(p as *[u8; N]);
    size_of_array_in_memory::<u8, N>(p as *[u8; N]); //~should_fail
}
@*/

fn main() {}
