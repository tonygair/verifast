#![allow(warnings)]
// These attributes do not matter to anything but the code that uses the fn or struct.
pub fn f(x: u8) -> u8 {
    /// A doc comment
    #[inline(always)] #[must_use] #[allow(dead_code)] fn only_here(x: u8) -> u8 { x }
    x
}
pub fn g(x: u8) -> u8 {
    x
}
fn main() {}
