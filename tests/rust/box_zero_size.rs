// verifast_options{ignore_unwind_paths}

// A Box of a type of size 0 has no allocation (G310): into_raw gives no alloc_block, and from_raw needs none.
#![feature(allocator_api)]
#![feature(box_vec_non_null)]
use std::alloc::{dealloc, Layout};

struct Unit;
//@ pred <Unit>.own(t, s) = true;

unsafe fn dealloc_unit()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let u = Unit;
    //@ close drop_perm::<Unit>(false, True, t, u);
    let p = Box::into_raw(Box::new(u));
    //@ open drop_perm(_, _, _, _);
    //@ to_u8s_(p);
    let l = Layout::new::<Unit>();
    dealloc(p as *mut u8, l); //~should_fail
}

unsafe fn u64_from_raw_without_block(p: *mut u64)
//@ req thread_token(?t) &*& *p |-> ?u;
//@ ens thread_token(t);
{
    let b = Box::from_raw(p); //~should_fail
    std::process::abort();
}

unsafe fn unit_round_trip()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let u = Unit;
    //@ close drop_perm::<Unit>(false, True, t, u);
    let p = Box::into_raw(Box::new(u));
    //@ open drop_perm(_, _, _, _);
    let b = Box::from_raw(p);
    //@ close <Unit>.own(t, u);
    //@ std::boxed::Box_to_own(b);
}

unsafe fn dealloc_u64()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let u = 5u64;
    //@ close drop_perm::<u64>(false, True, t, u);
    let p = Box::into_raw(Box::new(u));
    //@ open drop_perm(_, _, _, _);
    //@ to_u8s_(p);
    let l = Layout::new::<u64>();
    dealloc(p as *mut u8, l);
}

unsafe fn leak_unit<A: std::alloc::Allocator>(b: Box<Unit, A>)
//@ req std::boxed::Box_in::<Unit, A>(?t, b, ?alloc_id, ?u);
//@ ens true;
{
    let r = Box::leak(b);
    //@ assert std::alloc::alloc_block_in(alloc_id, _, _); //~should_fail
    std::process::abort();
}

unsafe fn leak_u64<A: std::alloc::Allocator>(b: Box<u64, A>)
//@ req std::boxed::Box_in::<u64, A>(?t, b, ?alloc_id, ?u);
//@ ens true;
{
    let r = Box::leak(b);
    //@ assert std::alloc::alloc_block_in(alloc_id, _, _);
    std::process::abort();
}

unsafe fn into_non_null_unit<A: std::alloc::Allocator>(b: Box<Unit, A>)
//@ req std::boxed::Box_in::<Unit, A>(?t, b, ?alloc_id, ?u);
//@ ens true;
{
    let r = Box::into_non_null_with_allocator(b);
    //@ assert std::alloc::alloc_block_in(alloc_id, _, _); //~should_fail
    std::process::abort();
}

unsafe fn into_non_null_u64<A: std::alloc::Allocator>(b: Box<u64, A>)
//@ req std::boxed::Box_in::<u64, A>(?t, b, ?alloc_id, ?u);
//@ ens true;
{
    let r = Box::into_non_null_with_allocator(b);
    //@ assert std::alloc::alloc_block_in(alloc_id, _, _);
    std::process::abort();
}

fn main() {}
