#![allow(warnings)]
#![feature(specialization)]
 pub trait Sp {} pub trait Tr { fn f() -> u8; } impl<T> Tr for T { default fn f() -> u8 { 1 } } impl<T: Sp> Tr for T { fn f() -> u8 { static S: u8 = 1; const P: &&u8 = &&S; **P } }
fn main() {}
