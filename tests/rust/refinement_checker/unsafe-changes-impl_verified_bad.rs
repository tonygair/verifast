#![allow(warnings)]
#![feature(specialization)]
// The MIR of `f` is the same in both crates, but another impl applies.
unsafe fn helper() {}
struct W<T>(T);
trait A { fn which(&self) -> u8; }
impl<F> A for W<F> { default fn which(&self) -> u8 { 2 } }
impl<F: Fn()> A for W<F> { fn which(&self) -> u8 { 1 } }
pub fn f() -> u8 { W(helper).which() }
fn main() { println!("{}", f()); }
