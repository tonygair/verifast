// The verified crate has a `use` inside the fn.
mod m { pub fn g() -> u8 { 2 } }
fn g() -> u8 { 1 }
pub fn f() -> u8 { m::g(); g() }
fn main() {}
