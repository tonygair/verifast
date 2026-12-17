// The names are swapped, and the bodies with them. So this is the same program.
#![allow(non_snake_case)]

pub trait Tr {
    fn g(x: u8) -> u8;
}

pub struct S<A> {
    a: A,
}

pub fn types<U: Tr, T: Tr>(o: Option<u8>) -> Option<u8> {
    o.map(|x| U::g(x))
}

pub fn consts<const N: usize, const M: usize>(o: Option<u8>) -> Option<usize> {
    o.map(|x| N)
}

impl<A: Tr> S<A> {
    pub fn impl_and_fn<U: Tr, T: Tr>(o: Option<u8>) -> Option<(u8, u8)> {
        o.map(|x| (A::g(x), U::g(x)))
    }
}

pub fn wrapped<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    types__VeriFast_wrapper::<U, T>(o)
}

fn types__VeriFast_wrapper<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    o.map(|x| T::g(x))
}
