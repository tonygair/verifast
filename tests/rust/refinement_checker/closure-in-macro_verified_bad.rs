#![allow(warnings)]
macro_rules! k { ($e:expr) => { (|| -> u8 { 1 }) } }
pub fn g() -> fn() -> u8 { let r: fn() -> u8 = k!(1); r }
pub fn f() -> fn() -> u8 { k!(2) }
