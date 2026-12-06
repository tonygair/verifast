#![allow(warnings)]
pub trait A { const C: usize; } pub trait B { const C: usize; }
pub const K: usize = 1; mod m1 { pub const Q: usize = 1; } mod m2 { pub const Q: usize = 2; }
pub fn a(i: usize) { fn fail(i: usize) -> ! { panic!("bad {i}") } let j = i; if j == 0 { fail(i) } }
fn main() {}
