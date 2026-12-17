#![allow(warnings)]
pub fn a() -> u8 { const C: u8 = 2; fn h() -> u8 { let f = || C; f() } h() }
fn main() {}
