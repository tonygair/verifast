#![allow(warnings)]
pub fn a() -> u8 { let f = || { static S: u8 = 2; const P: &&u8 = &&S; **P }; f() }
fn main() {}
