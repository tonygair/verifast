#![allow(warnings)]
pub fn a<T>() -> usize { const { size_of::<T>() + 1 } }
fn main() {}
