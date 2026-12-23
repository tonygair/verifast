// Must-fail cases for allocator_grow_keeps.rs: grow says nothing of the bytes past the old size.
#![feature(allocator_api)]

use std::alloc::{Allocator, Layout};
use std::ptr::NonNull;
//@ use std::alloc::Allocator;

// The whole new block is not the old one.
unsafe fn grow_whole<'a, A: Allocator>(alloc: &'a A, ptr: NonNull<u8>, old_layout: Layout, new_layout: Layout) -> NonNull<[u8]>
/*@
req thread_token(?t) &*& Allocator::<&'a A>(t, alloc, ?alloc_id) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(alloc)) &*&
    std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
    old_layout.size() <= new_layout.size();
@*/
/*@
ens thread_token(t) &*& Allocator::<&'a A>(t, alloc, alloc_id) &*& [q]lifetime_token('a) &*&
    std::alloc::alloc_block_in(alloc_id, result.as_ptr() as *u8, new_layout) &*&
    array_at_lft_(alloc_id.lft, result.as_ptr() as *u8, new_layout.size(), bs); //~should_fail
@*/
{
    match alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout) {
        Ok(p) => p,
        Err(_) => std::process::abort(),
    }
}

// The first byte past the old size is not known to be uninitialised.
unsafe fn grow_past<'a, A: Allocator>(alloc: &'a A, ptr: NonNull<u8>, old_layout: Layout, new_layout: Layout) -> NonNull<[u8]>
/*@
req thread_token(?t) &*& Allocator::<&'a A>(t, alloc, ?alloc_id) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(alloc)) &*&
    std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
    old_layout.size() < new_layout.size();
@*/
/*@
ens thread_token(t) &*& Allocator::<&'a A>(t, alloc, alloc_id) &*& [q]lifetime_token('a) &*&
    std::alloc::alloc_block_in(alloc_id, result.as_ptr() as *u8, new_layout) &*&
    array_at_lft_(alloc_id.lft, result.as_ptr() as *u8, new_layout.size(), ?bs1) &*&
    nth(old_layout.size(), bs1) == none; //~should_fail
@*/
{
    match alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout) {
        Ok(p) => p,
        Err(_) => std::process::abort(),
    }
}

fn main() {}
