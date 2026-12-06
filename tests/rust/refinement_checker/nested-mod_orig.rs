#![allow(warnings)]
pub fn a() -> u8 { mod m { pub static S: u8 = 1; } const P: &&u8 = &&m::S; **P }
fn main() {}
