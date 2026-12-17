// into_inner is given the allocator, too, and runs its `deallocate`. That can write to what a mutable reference in the allocator points to. This is
// undefined behavior here, because the call protects that reference, but not in the verified version.
#![feature(allocator_api)]
#![feature(box_into_inner)]
use std::alloc::Allocator;
pub unsafe fn f<T, A: Allocator>(pb: *mut Box<T, A>) -> T {
    let b = unsafe { std::ptr::read(pb) };
    Box::into_inner(b)
}
fn main() {}
