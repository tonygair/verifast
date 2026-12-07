#![allow(warnings)]
pub fn a() -> u32 {
 #[track_caller]
 fn g() -> u32 {
 std::panic::Location::caller().line() }
 g() }
fn main() { println!("{}", a()); }
