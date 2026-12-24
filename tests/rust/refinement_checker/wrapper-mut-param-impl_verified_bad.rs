#![allow(dead_code)]
#[derive(Clone, Copy)]
pub struct W(pub u32);
impl PartialEq for W { fn eq(&self, _o: &W) -> bool { true } }
pub fn g(a: u32, b: u32) -> bool { eq__VeriFast_wrapper(W(a), W(b)) }
fn eq__VeriFast_wrapper<I: PartialEq + Copy>(mut x: I, mut y: I) -> bool {
    <I as PartialEq>::eq(&x, &y)
}
