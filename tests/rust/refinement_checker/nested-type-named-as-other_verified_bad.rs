#![allow(warnings)]
pub mod f { pub struct A(u8); }
pub fn f() -> usize { struct A(u64); std::mem::size_of::<A>() }
fn main() { println!("{}", f()); }
