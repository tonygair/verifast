#![allow(warnings)]
pub mod f { pub struct A(u8); }
pub fn f() -> usize { std::mem::size_of::<::f::A>() }
fn main() { println!("{}", f()); }
