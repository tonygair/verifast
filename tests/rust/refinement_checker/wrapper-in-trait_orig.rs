#![allow(warnings)]
pub struct S;
trait T {
}
impl T for S {
}
fn g<X: T>(x: &X) -> u8 { 1 }
pub fn f() -> u8 { g(&S) }
fn main() { println!("{}", f()); }
