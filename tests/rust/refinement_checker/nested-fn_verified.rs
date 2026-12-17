#![allow(warnings)]

pub fn a() -> u8 { const C: u8 = 1; fn h() -> u8 { C } let r = h(); r }
fn main() {}
