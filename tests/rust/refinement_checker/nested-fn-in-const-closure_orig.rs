#![allow(warnings)]
pub const F: fn() -> u8 = || { const C: u8 = 1; fn h() -> u8 { C } h() };
fn main() { println!("{}", F()); }
