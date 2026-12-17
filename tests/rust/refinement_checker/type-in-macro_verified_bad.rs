#![allow(warnings)]
// The text and the MIR of `f` are the same in both crates, but not the struct in its closure. The closure in `g` has no struct.
macro_rules! sel { (1 $($t:tt)*) => { 1 }; (2 $($t:tt)*) => { { $($t)* std::mem::size_of::<S>() as u8 } } }
macro_rules! k { ($n:tt) => { (|| -> u8 { sel!($n struct S(u64);) }) } }
pub fn g() -> fn() -> u8 { let r: fn() -> u8 = k!(1); r }
pub fn f() -> fn() -> u8 { k!(2) }
fn main() { println!("{}", f()()); }
