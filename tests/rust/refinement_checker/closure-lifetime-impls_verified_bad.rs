#![allow(coherence_leak_check)]

pub type A = for<'a, 'b> fn(*mut &'a u8, *mut &'b u8, *mut &'a u8);
pub type B = for<'a, 'b> fn(*mut &'a u8, *mut &'b u8, *mut &'b u8);

pub trait Tr {
    fn f(self, v: Option<u8>) -> Option<u8>;
}

impl Tr for A {
    fn f(self, v: Option<u8>) -> Option<u8> { match v { None => None, Some(x) => Some(x ^ 1) } }
}

impl Tr for B {
    fn f(self, v: Option<u8>) -> Option<u8> { match v { None => None, Some(x) => Some(x ^ 1) } } // not `x ^ 2`
}
