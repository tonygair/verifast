#![allow(warnings)]
pub fn go() -> u8 { let x = 1; x }
fn main() { println!("{}", go()); extern "C" { fn getpid() -> i32; } println!("{}", unsafe { getpid() } == 7); }
