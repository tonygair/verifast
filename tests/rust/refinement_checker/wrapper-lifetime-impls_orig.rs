// Like closure-lifetime-impls, with a wrapper fn in place of a closure. The refinement checker must inline each impl's own wrapper.
#![allow(coherence_leak_check, non_snake_case)]

pub type A = for<'a, 'b> fn(*mut &'a u8, *mut &'b u8, *mut &'a u8);
pub type B = for<'a, 'b> fn(*mut &'a u8, *mut &'b u8, *mut &'b u8);

pub trait Tr {
    fn f(self, x: u8) -> u8;
}

impl Tr for A {
    fn f(self, x: u8) -> u8 {
        x ^ 1
    }
}

impl Tr for B {
    fn f(self, x: u8) -> u8 {
        x ^ 2
    }
}
