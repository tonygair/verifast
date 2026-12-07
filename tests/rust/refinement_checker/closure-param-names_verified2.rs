// New names, and no closures.
#![allow(non_snake_case)]

pub trait Tr {
    fn g(x: u8) -> u8;
}

pub struct S<A> {
    a: A,
}

pub fn types<P: Tr, Q: Tr>(o: Option<u8>) -> Option<u8> {
    match o { None => None, Some(x) => Some(P::g(x)) }
}

pub fn consts<const I: usize, const J: usize>(o: Option<u8>) -> Option<usize> {
    match o { None => None, Some(x) => Some(I) }
}

impl<A: Tr> S<A> {
    pub fn impl_and_fn<P: Tr, Q: Tr>(o: Option<u8>) -> Option<(u8, u8)> {
        match o { None => None, Some(x) => Some((A::g(x), P::g(x))) }
    }
}

pub fn wrapped<P: Tr, Q: Tr>(o: Option<u8>) -> Option<u8> {
    match o { None => None, Some(x) => Some(Q::g(x)) }
}
