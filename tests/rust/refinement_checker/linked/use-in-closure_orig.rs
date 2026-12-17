// A `use` of one item of the crate, under a name, in an inner block of a closure.
pub fn f() -> u8 {
    let c = || { { #[allow(unused_imports)] use alloc7::A as Z; } 1 };
    c()
}
