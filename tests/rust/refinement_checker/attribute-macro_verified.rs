#![allow(warnings)]
#![feature(macro_attr)]
// This macro's output is one fn, so it does not matter that the macro sees the text.
macro_rules! same { attr() ($($t:tt)*) => { $($t)* } }
#[same] pub fn f() -> u8 { let r = 1; r }
fn main() {}
