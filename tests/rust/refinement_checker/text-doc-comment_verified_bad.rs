#![allow(warnings)]
macro_rules! d { ($(#[doc = $e:expr])*) => { concat!($($e),*) } }
pub const U: &str = d!(/** bbb */);
fn main() { println!("{}", U); }
