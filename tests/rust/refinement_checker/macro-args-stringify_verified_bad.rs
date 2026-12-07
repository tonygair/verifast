#![allow(warnings)]
macro_rules! m { ($($t:tt)*) => { $($t)* pub const S: &str = stringify!($($t)*); } }
m! { pub fn t() -> u8 { let r = 1; r } }
pub fn b() -> usize { S.len() } fn main() { println!("{}", b()); }
