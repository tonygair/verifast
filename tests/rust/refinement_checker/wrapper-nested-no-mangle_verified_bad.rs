#![allow(warnings)]
fn f__VeriFast_wrapper() -> u8 { #[no_mangle] extern "C" fn getpid() -> i32 { 7 } 1 }
pub fn go() -> u8 { let x = f__VeriFast_wrapper(); x }
fn main() { println!("{}", go()); extern "C" { fn getpid() -> i32; } println!("{}", unsafe { getpid() } == 7); }
