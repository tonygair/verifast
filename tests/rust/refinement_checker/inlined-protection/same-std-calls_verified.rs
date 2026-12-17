#![feature(allocator_api)]
#![feature(box_into_inner)]
use std::alloc::Allocator;
use std::ptr::NonNull;
pub fn f<T, A: Allocator>(b: Box<T, A>) -> T {
    let c = b;
    let r = Box::into_inner(c);
    r
}
pub unsafe fn g<'a>(p: NonNull<u32>) -> &'a mut u32 {
    let q = p;
    let mut p = q;
    unsafe { p.as_mut() }
}
fn main() {}
