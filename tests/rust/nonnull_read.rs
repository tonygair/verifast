// The spec of `NonNull::<T>::read` (std/lib.rsspec): it needs a fraction of an initialized chunk, gives it back unchanged,
// and its result is the value. Lines marked should_fail must be refused.
#![allow(dead_code)]
use std::ptr::NonNull;

// Positive: the value read is the value in memory, and the chunk is given back.
unsafe fn read_ok(p: NonNull<u32>) -> u32
//@ req [?f](*p.as_ptr() |-> ?v);
//@ ens [f](*p.as_ptr() |-> v) &*& result == v;
{
    p.read()
}

// Positive: a read through a pointer made by NonNull::add.
unsafe fn read_second(p: NonNull<u16>) -> u16
//@ req [?f](*(p.as_ptr() + 1) |-> ?v) &*& pointer_within_limits(p.as_ptr() + 1) == true;
//@ ens [f](*(p.as_ptr() + 1) |-> v) &*& result == v;
{
    p.add(1).read()
}

// Positive: reading twice gives the same value, and memory is unchanged.
unsafe fn read_twice(p: NonNull<u64>)
//@ req [1/2](*p.as_ptr() |-> ?v);
//@ ens [1/2](*p.as_ptr() |-> v);
{
    let a = p.read();
    let b = p.read();
    //@ assert a == b;
    //@ assert false; //~should_fail
}

// Uninitialized memory cannot be read.
unsafe fn read_uninit(p: NonNull<u32>)
//@ req *p.as_ptr() |-?-> _;
//@ ens *p.as_ptr() |-?-> _;
{
    let _x = p.read(); //~should_fail
}

// Memory that is not owned cannot be read.
unsafe fn read_unowned(p: NonNull<u32>)
//@ req true;
//@ ens true;
{
    let _x = p.read(); //~should_fail
}

// A chunk next to the one read does not do.
unsafe fn read_neighbour(p: NonNull<u32>)
//@ req *(p.as_ptr() + 1) |-> _;
//@ ens *(p.as_ptr() + 1) |-> _;
{
    let _x = p.read(); //~should_fail
}

// A misaligned u32: no chunk can be made at an odd address from bytes, so there is nothing to read.
unsafe fn read_misaligned(p: *mut u8)
//@ req p[..4] |-> ?bs &*& p as usize % 4 == 1;
//@ ens true;
{
    //@ from_u8s_::<u32>(p as *u32); //~should_fail
    let nn = NonNull::new_unchecked(p as *mut u32);
    let _x = nn.read();
    std::process::abort();
}

// A ZST: a chunk at an aligned dangling address can be read, from an empty array.
unsafe fn read_zst_ok(p: NonNull<[u64; 0]>)
//@ req p.as_ptr() as usize % std::mem::align_of::<u64>() == 0;
//@ ens true;
{
    //@ close array::<u64>(p.as_ptr() as *u64, 0, nil);
    //@ array_to_Array::<u64, 0>(p.as_ptr());
    let _a = p.read();
    //@ leak *p.as_ptr() |-> _;
}

// A ZST at a misaligned address: no chunk.
unsafe fn read_zst_misaligned(p: *mut u8)
//@ req *p |-> ?v &*& p as usize % 8 == 1;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    //@ array_to_Array::<u64, 0>(p as *[u64; 0]); //~should_fail
    let nn = NonNull::new_unchecked(p as *mut [u64; 0]);
    let _a = nn.read();
    std::process::abort();
}

// Half the chunk does not become the whole one.
unsafe fn read_frac(p: NonNull<u32>)
//@ req [1/2](*p.as_ptr() |-> ?v);
//@ ens true;
{
    let _a = p.read();
    //@ assert [1](*p.as_ptr() |-> _); //~should_fail
    std::process::abort();
}

fn main() {}
