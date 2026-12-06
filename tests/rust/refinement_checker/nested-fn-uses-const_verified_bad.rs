#![allow(warnings)]
pub fn a() -> u8 { const C: u8 = 2; fn h() -> u8 { C } h() }
fn main() {}
