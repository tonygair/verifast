#![allow(warnings)]
pub struct O; pub trait T { fn m(&self) -> u8 { 2 } } impl T for O {}
impl O { pub fn m(this: &Self) -> u8 { 1 } }
pub fn b() -> u8 { O.m() } fn main() { println!("{}", b()); }
