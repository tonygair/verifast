#![allow(warnings)]
pub trait A { const C: usize; } pub trait B { const C: usize; }
pub const K: usize = 1; mod m1 { pub const Q: usize = 1; } mod m2 { pub const Q: usize = 2; }
fn k() -> u8 { 1 } pub fn a() -> u8 { fn k() -> u8 { 2 } { } fn h() -> u8 { k() } h() }
fn main() {}
