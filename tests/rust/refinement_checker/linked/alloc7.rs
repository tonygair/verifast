// A crate with a global allocator that fills new memory with 7.
use std::alloc::{GlobalAlloc, Layout, System};
pub struct A;
unsafe impl GlobalAlloc for A {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = System.alloc(l);
        if !p.is_null() { std::ptr::write_bytes(p, 7, l.size()); }
        N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { System.dealloc(p, l) }
}
pub static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
#[global_allocator]
static G: A = A;
#[no_mangle]
pub extern "C" fn linked_here() -> i32 { 1 }
