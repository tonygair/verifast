#![allow(warnings)]
// These attributes do not matter to anything but the code that uses the fn or struct. Still refused: the two crates must have the same items.
pub fn f(x: u8) -> u8 { x }
pub fn g(x: u8) -> u8 {
    #[repr(C)] struct OnlyHere(u8);
    x
}
fn main() {}
