// The closure in F is the same in both crates, so the static inside it is fine.
#![allow(warnings)]
pub static F: fn() -> &'static u8 = || { static S: u8 = 1; &S };
pub fn a() -> u8 { let r = 1; r }
fn main() { println!("{} {}", F(), a()); }
