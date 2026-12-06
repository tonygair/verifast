#![allow(warnings)]
pub trait T { const A: u8; } impl T for u8 { const A: u8 = 1; }
pub fn a<X: T>() -> &'static [u8] { &[7, X::A] }
fn main() { println!("{:?}", a::<u8>()); }
