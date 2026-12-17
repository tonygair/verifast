#![allow(warnings)]
pub const U: &str = "http://a.example";
pub fn b() -> &'static str { U } fn main() { println!("{}", b()); }
