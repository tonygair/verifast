#![allow(warnings)]
pub struct O; pub fn a() { impl O { const C: u8 = 2; } } pub fn b() -> u8 { O::C }
fn main() {}
