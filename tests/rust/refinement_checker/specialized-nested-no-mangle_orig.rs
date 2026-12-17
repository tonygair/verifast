#![allow(warnings)]
fn f<R>(_r: R) -> u8 { 1 }

pub fn go() -> u8 { f(0u8) }
fn main() { println!("{}", go()); extern "C" { fn getpid() -> i32; } println!("{}", unsafe { getpid() } == 7); }
