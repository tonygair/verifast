#![allow(warnings)]
pub fn a() -> u8 { const C: u8 = 1; fn h() -> u8 { fn k() -> u8 { C } k() } h() }
fn main() {}
