#![allow(warnings)]
pub const U: &str = "http://b.example";
pub fn b() -> &'static str { U } fn main() { println!("{}", b()); }
