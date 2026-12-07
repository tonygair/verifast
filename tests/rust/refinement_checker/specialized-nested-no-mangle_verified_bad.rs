#![allow(warnings)]
fn f<R>(_r: R) -> u8 { 1 }
fn f__VeriFast_specialized(_r: u8) -> u8 { #[no_mangle] extern "C" fn getpid() -> i32 { 7 } 1 }
pub fn go() -> u8 { f__VeriFast_specialized(0u8) }
fn main() { println!("{}", go()); extern "C" { fn getpid() -> i32; } println!("{}", unsafe { getpid() } == 7); }
