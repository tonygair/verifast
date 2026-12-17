#![allow(warnings)]
pub unsafe fn helper() {}
struct W<T>(T);
trait A { fn which(&self) -> u8; }
trait B { fn which(&self) -> u8; }
impl<F: Fn()> A for W<F> { fn which(&self) -> u8 { 1 } }
impl<F> B for &W<F> { fn which(&self) -> u8 { 2 } }
pub fn f() -> u8 { (&W(helper)).which() }
