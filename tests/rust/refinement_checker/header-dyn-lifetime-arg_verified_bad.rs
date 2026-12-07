#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub fn f<'a, 'b>(x: &'a u8, y: &'b u8, g: Box<dyn Get + 'b>) -> u8 { let r = 1; r }
fn main() {}
