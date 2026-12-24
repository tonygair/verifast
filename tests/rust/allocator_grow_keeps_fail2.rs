// From the attack on change B: the strengthened Allocator::grow spec must not give more than the Ok arm's prefix.
#![feature(allocator_api)]

use std::alloc::{Allocator, Layout};
use std::ptr::NonNull;
//@ use std::alloc::Allocator;

// A smaller new layout: grow's precondition refuses the call.
unsafe fn grow_smaller<'a, A: Allocator>(alloc: &'a A, ptr: NonNull<u8>, old_layout: Layout, new_layout: Layout) -> NonNull<[u8]>
/*@
req thread_token(?t) &*& Allocator::<&'a A>(t, alloc, ?alloc_id) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(alloc)) &*&
    std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
    new_layout.size() < old_layout.size();
@*/
//@ ens true;
//@ on_unwind_ens true;
{
    match alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout) { //~should_fail
        Ok(p) => p,
        Err(_) => std::process::abort(),
    }
}

// The unwind arm gives nothing back: claiming the old block there is refused.
unsafe fn grow_unwind<'a, A: Allocator>(alloc: &'a A, ptr: NonNull<u8>, old_layout: Layout, new_layout: Layout) -> NonNull<[u8]>
/*@
req thread_token(?t) &*& Allocator::<&'a A>(t, alloc, ?alloc_id) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(alloc)) &*&
    std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
    old_layout.size() <= new_layout.size();
@*/
//@ ens true;
//@ on_unwind_ens array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), bs); //~should_fail
{
    match alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout) {
        Ok(p) => p,
        Err(_) => std::process::abort(),
    }
}

// The Ok arm keeps exactly the old prefix: one byte more than the old size is not known to be the old block's.
unsafe fn grow_one_more<'a, A: Allocator>(alloc: &'a A, ptr: NonNull<u8>, old_layout: Layout, new_layout: Layout) -> NonNull<[u8]>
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
    take(old_layout.size() + 1, bs1) == append(bs, [none]); //~should_fail
@*/
//@ on_unwind_ens thread_token(t) &*& Allocator::<&'a A>(t, alloc, alloc_id) &*& [q]lifetime_token('a);
{
    match alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout) {
        Ok(p) => p,
        Err(_) => std::process::abort(),
    }
}

fn main() {}
