#![allow(warnings)]
#![feature(decl_macro)]
pub macro mk($n:ident, $e:expr) { pub fn $n() -> u32 { let r: u32 = $e; r } }
mk!(five, 5);
fn main() {}
