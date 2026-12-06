#![allow(warnings)]
pub const U: &str = "a    b";
pub fn b() -> usize { U.len() } fn main() { println!("{}", b()); }
