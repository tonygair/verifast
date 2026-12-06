// SOUNDNESS (G225): an empty array chunk, array::<u64>(p, 0, nil), can be made at any address. But a [u64; 0] in memory is
// aligned, like any value, and a read or write of one at another address is undefined behaviour.

#![allow(dead_code)]

struct Z { a: [u64; 0], b: u8 }

unsafe fn as_value(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    //@ array_to_Array::<u64, 0>(p as *[u64; 0]); //~should_fail
}

unsafe fn read(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    let _a = *(p as *mut [u64; 0]); //~should_fail
}

unsafe fn write(p: *mut u8, a: [u64; 0])
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array_::<u64>(p as *u64, 0, nil);
    *(p as *mut [u64; 0]) = a; //~should_fail
}

unsafe fn read_field(p: *mut Z)
//@ req pointer_within_limits(&(*p).a as *u64) == true;
//@ ens true;
{
    //@ close array::<u64>(&(*p).a as *u64, 0, nil);
    let _a = (*p).a; //~should_fail
}

unsafe fn aligned(p: *mut u64)
//@ req *p |-> ?v &*& p as usize % std::mem::align_of::<u64>() == 0;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p, 0, nil);
    let _a = *(p as *mut [u64; 0]);
    //@ array_to_Array::<u64, 0>(p as *[u64; 0]);
    //@ Array_to_array::<u64, 0>(p as *[u64; 0]);
    //@ open array::<u64>(p, 0, _);
}

// An array that is not empty needs nothing more.
unsafe fn not_empty(p: *mut u64)
//@ req p[..2] |-> ?vs;
//@ ens p[..2] |-> vs;
{
    let _a = *(p as *mut [u64; 2]);
}

fn main() {}
