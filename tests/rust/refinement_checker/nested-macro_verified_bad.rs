#![allow(warnings)]
pub fn a() -> u8 { macro_rules! m { () => { 2 } } fn h() -> u8 { m!() } h() }
fn main() {}
