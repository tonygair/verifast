// A `use` links the crate too: the original gets another global allocator.
pub fn f() -> u8 {
    use alloc7 as _;
    1
}
