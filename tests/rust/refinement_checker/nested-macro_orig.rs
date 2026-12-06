#![allow(warnings)]
pub fn a() -> u8 { macro_rules! m { () => { 1 } } fn h() -> u8 { m!() } h() }
fn main() {}
