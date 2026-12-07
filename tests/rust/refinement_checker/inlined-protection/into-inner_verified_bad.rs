#![feature(allocator_api)]
#![feature(box_into_inner)]
use std::alloc::Allocator;
pub unsafe fn f<T, A: Allocator>(pb: *mut Box<T, A>) -> T {
    let b = unsafe { std::ptr::read(pb) };
    *b
}
fn main() {}
