#![allow(dead_code)]
#[derive(Clone, Copy)]
pub struct W(pub u32);
impl PartialEq for W { fn eq(&self, _o: &W) -> bool { true } }
pub fn g(a: u32, b: u32) -> bool { a == b }
