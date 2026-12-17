#![allow(warnings)]
pub struct N<const K: u8>; impl<const K: u8> N<K> { fn g() -> u8 { K } } pub fn a() -> u8 { type A = N<2>; fn h() -> u8 { A::g() } h() }
fn main() {}
