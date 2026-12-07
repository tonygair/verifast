#![allow(warnings)]
macro_rules! k { ($e:expr) => { (|| -> u8 { $e }) } }
pub fn g() -> fn() -> u8 { k!(1) }
pub fn f() -> fn() -> u8 { k!(2) }
