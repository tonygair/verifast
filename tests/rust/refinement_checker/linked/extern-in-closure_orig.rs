// What is inside a closure is not in the list of items. The original links a crate with another global allocator.
pub fn f() -> u8 {
    let c = || { extern crate alloc7 as _; 1 };
    c()
}
