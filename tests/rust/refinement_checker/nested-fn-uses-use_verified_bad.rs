#![allow(warnings)]
mod m1 { pub fn g() -> u8 { 1 } } mod m2 { pub fn g() -> u8 { 2 } } pub fn a() -> u8 { use m2::g; fn h() -> u8 { g() } h() }
fn main() {}
