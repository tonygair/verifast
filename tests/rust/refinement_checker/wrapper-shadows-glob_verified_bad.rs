#![allow(warnings)]
mod o { mod i { pub fn g() -> u8 { 1 } } pub use self::i::g as w__VeriFast_wrapper; } use o::*;
fn w__VeriFast_wrapper() -> u8 { 2 }
pub fn b() -> u8 { w__VeriFast_wrapper() } fn main() { println!("{}", b()); }
