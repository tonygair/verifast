#![allow(warnings)]
pub trait T { fn m(&self) -> u8 { 2 } } impl T for a::O {}
mod a { pub struct O; impl O { pub(crate) fn m(&self) -> u8 { 1 } } }
pub fn b() -> u8 { a::O.m() } fn main() { println!("{}", b()); }
