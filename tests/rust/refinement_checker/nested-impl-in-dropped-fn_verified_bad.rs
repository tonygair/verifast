#![allow(warnings)]

pub struct O; pub trait T { const C: u8 = 2; } impl T for O {} pub fn a() { } pub fn b() -> u8 { O::C }
fn main() {}
