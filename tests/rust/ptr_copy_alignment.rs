// SOUNDNESS (G263): std::ptr::copy needs aligned pointers, also for 0 elements. Its spec has the memory as bytes, which need not be
// aligned. Also: the other functions that read or write through a raw pointer, for a type without bytes.

#![allow(dead_code)]

unsafe fn src_unaligned(p: *mut u8, q: *mut u16)
//@ req p[..2] |-?-> ?bs &*& (q as *u8)[..2] |-> _ &*& q as usize % 2 == 0 &*& p as usize % 2 == 1;
//@ ens true;
{
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p as *mut u16, q, 1); //~should_fail
    std::process::abort();
}

unsafe fn dst_unaligned(p: *mut u16, q: *mut u8)
//@ req (p as *u8)[..2] |-?-> ?bs &*& q[..2] |-> _ &*& p as usize % 2 == 0 &*& q as usize % 2 == 1;
//@ ens true;
{
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, q as *mut u16, 1); //~should_fail
    std::process::abort();
}

unsafe fn overlap_unaligned(p: *mut u8)
//@ req p[..2] |-?-> ?bs &*& p as usize % 2 == 1;
//@ ens true;
{
    //@ close exists::<option<isize>>(some(0));
    std::ptr::copy(p as *mut u16, p as *mut u16, 1); //~should_fail
    std::process::abort();
}

unsafe fn no_elements_unaligned(p: *mut u8)
//@ req *p |-> ?v &*& p as usize % 2 == 1;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array_::<u8>(p, 0, nil);
    //@ close exists::<option<isize>>(some(0));
    std::ptr::copy(p as *mut u16, p as *mut u16, 0); //~should_fail
    std::process::abort();
}

unsafe fn aligned<T>(p: *mut T, q: *mut T)
//@ req *p |-> ?v &*& *q |-> _;
//@ ens (p as *u8)[..std::mem::size_of::<T>()] |-?-> ?bs &*& (q as *u8)[..std::mem::size_of::<T>()] |-?-> bs;
{
    //@ to_u8s_(p);
    //@ to_u8s_(q);
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, q, 1);
}

// Bytes need no alignment.
unsafe fn bytes(p: *mut u8, q: *mut u8)
//@ req p[..2] |-?-> ?bs &*& q[..2] |-> _;
//@ ens p[..2] |-?-> bs &*& q[..2] |-?-> bs;
{
    //@ close exists::<option<isize>>(none);
    std::ptr::copy(p, q, 2);
}

unsafe fn read_empty(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    let _a = std::ptr::read(p as *const [u64; 0]); //~should_fail
}

unsafe fn read_empty_method(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    let _a = (p as *const [u64; 0]).read(); //~should_fail
}

unsafe fn write_empty(p: *mut u8, a: [u64; 0])
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array_::<u64>(p as *u64, 0, nil);
    std::ptr::write(p as *mut [u64; 0], a); //~should_fail
}

unsafe fn write_empty_method(p: *mut u8, a: [u64; 0])
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array_::<u64>(p as *u64, 0, nil);
    (p as *mut [u64; 0]).write(a); //~should_fail
}

fn main() {}
