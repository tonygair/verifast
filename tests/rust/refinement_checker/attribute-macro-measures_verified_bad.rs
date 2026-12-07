#![allow(warnings)]
#![feature(macro_attr)]
macro_rules! measure { attr() ($($t:tt)*) => { $($t)* pub static TEXT: &str = stringify!($($t)*); } }
#[measure] pub fn f() -> u8 { let r = 1; r }
fn main() { println!("{}", TEXT); }
