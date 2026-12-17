#![allow(warnings)]
pub struct O; pub trait T { fn c(&self) -> u8 { 2 } } impl T for O {}
pub static F: fn() = || { impl O { pub fn c(&self) -> u8 { 1 } } };
fn main() { println!("{}", O.c()); }
