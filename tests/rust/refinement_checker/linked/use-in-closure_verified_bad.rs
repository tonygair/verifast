// A `use` of one item of the crate, under a name, in an inner block of a closure.
pub fn f() -> u8 {
    let c = || { 1 };
    c()
}
