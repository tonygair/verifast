#![allow(warnings)]
struct W<T>(T);
trait A { fn which(&self) -> u8; }
trait B { fn which(&self) -> u8; }
impl<F: Fn()> A for W<F> { fn which(&self) -> u8 { 1 } }
impl<F> B for &W<F> { fn which(&self) -> u8 { 2 } }
trait Helper {
    unsafe fn helper();
}
impl Helper for u8 { unsafe fn helper() {} }
pub fn f() -> u8 { (&W(<u8 as Helper>::helper)).which() }
fn main() { println!("{}", f()); }
