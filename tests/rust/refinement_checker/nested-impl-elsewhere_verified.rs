#![allow(warnings)]

pub struct O; pub fn s() { impl O { const C: u8 = 1; } } pub fn a() -> u8 { let r = O::C; r }
fn main() {}
