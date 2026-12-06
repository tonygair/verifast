#![allow(warnings)]
pub struct O; pub trait T { fn c(&self) -> u8 { 2 } } impl T for O {}
pub static F: fn() = || { };
fn main() { println!("{}", O.c()); }
