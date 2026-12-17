#![allow(warnings)]
pub trait A { const C: usize; } pub trait B { const C: usize; }
pub const K: usize = 1; mod m1 { pub const Q: usize = 1; } mod m2 { pub const Q: usize = 2; }
pub fn a<T>() -> usize { const { size_of::<T>() + 2 }; const { size_of::<T>() + 1 } }
fn main() {}
