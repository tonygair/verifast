mod m { pub fn g() -> u8 { 2 } }
fn g() -> u8 { 1 }
pub fn f() -> u8 { use m::g; m::g(); g() }
fn main() {}
