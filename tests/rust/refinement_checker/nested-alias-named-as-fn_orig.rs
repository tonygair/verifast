#![allow(warnings)]
pub fn a() -> usize { type g = u8; fn g() -> usize { fn h() -> usize { std::mem::size_of::<g>() } h() } g() }
fn main() { println!("{}", a()); }
