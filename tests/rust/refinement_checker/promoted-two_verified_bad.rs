#![allow(warnings)]
pub trait T { const A: u8; const B: u8; } impl T for u8 { const A: u8 = 1; const B: u8 = 2; }
pub fn a<X: T>() -> (&'static u8, &'static u8) { (&X::B, &X::A) }
fn main() { println!("{:?}", a::<u8>()); }
