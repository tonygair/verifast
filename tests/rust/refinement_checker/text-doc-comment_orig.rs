#![allow(warnings)]
macro_rules! d { ($(#[doc = $e:expr])*) => { concat!($($e),*) } }
pub const U: &str = d!(/** a */);
fn main() { println!("{}", U); }
