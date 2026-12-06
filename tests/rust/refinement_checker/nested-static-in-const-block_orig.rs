#![allow(warnings)]
pub fn a() -> u8 { let p: &'static &'static u8 = const { static S: u8 = 1; &&S }; **p }
fn main() {}
