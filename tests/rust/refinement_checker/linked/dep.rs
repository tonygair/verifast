// Linked in, it replaces the global allocator: no allocation of more than 1 MiB.
use std::alloc::{GlobalAlloc, Layout, System};
pub struct A;
unsafe impl GlobalAlloc for A {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if l.size() > 1 << 20 { std::ptr::null_mut() } else { unsafe { System.alloc(l) } }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static G: A = A;
