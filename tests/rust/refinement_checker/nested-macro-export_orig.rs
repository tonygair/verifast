#![allow(warnings)]
pub fn a() { #[macro_export] macro_rules! mm { () => { 1 } } } pub fn b() -> u8 { crate::mm!() }
fn main() {}
