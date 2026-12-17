// What is inside a closure is not in the list of items. The original links a crate with another global allocator.
pub fn f() -> u8 {
    let c = || { 1 };
    c()
}
