#![allow(warnings)]
pub fn a() -> u8 { static S: u8 = 2; const P: &&u8 = &&S; **P }
fn main() {}
