#![allow(warnings)]

pub struct O; pub trait T { const C: u8 = 2; } impl T for O {} fn x__VeriFast_wrapper() { impl O { pub const C: u8 = 1; } } pub fn b() -> u8 { O::C }
fn main() {}
