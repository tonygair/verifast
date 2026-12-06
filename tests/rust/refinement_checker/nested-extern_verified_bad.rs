#![allow(warnings)]
pub fn a() -> i32 { unsafe extern "C" { #[link_name = "f2"] safe fn ff() -> i32; } ff() }
fn main() {}
