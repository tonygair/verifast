#![allow(warnings)]
pub struct S;
trait T {
    fn w__VeriFast_wrapper(x: &Self) -> u8 { 1 }
}
impl T for S {
    fn w__VeriFast_wrapper(x: &Self) -> u8 { 2 }
}
fn g<X: T>(x: &X) -> u8 { <X as T>::w__VeriFast_wrapper(x) }
pub fn f() -> u8 { g(&S) }
fn main() { println!("{}", f()); }
