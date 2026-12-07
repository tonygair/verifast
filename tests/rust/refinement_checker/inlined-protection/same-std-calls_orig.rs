// Calls that are not inlined in the original version, and that the verified version has, too. The rest of the fns differs.
#![feature(allocator_api)]
#![feature(box_into_inner)]
use std::alloc::Allocator;
use std::ptr::NonNull;
pub fn f<T, A: Allocator>(b: Box<T, A>) -> T {
    Box::into_inner(b)
}
pub unsafe fn g<'a>(p: NonNull<u32>) -> &'a mut u32 {
    let mut p = p;
    unsafe { p.as_mut() }
}
fn main() {}
