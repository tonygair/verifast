// SOUNDNESS (G229). The same for a predicate of std.
//@ pred std::alloc::alloc_block(ptr: *u8; layout: std::alloc::Layout) = layout == std::alloc::Layout::new::<u32>(); //~should_fail
fn main() {}
