// SOUNDNESS (G288): the verified copy can name the generic params differently. An inlined closure must get the args by the names in its own crate.
#![allow(non_snake_case)]

pub trait Tr {
    fn g(x: u8) -> u8;
}

pub struct S<A> {
    a: A,
}

pub fn types<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    o.map(|x| T::g(x))
}

pub fn consts<const M: usize, const N: usize>(o: Option<u8>) -> Option<usize> {
    o.map(|x| M)
}

impl<A: Tr> S<A> {
    pub fn impl_and_fn<T: Tr, U: Tr>(o: Option<u8>) -> Option<(u8, u8)> {
        o.map(|x| (A::g(x), T::g(x)))
    }
}

pub fn wrapped<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    match o { None => None, Some(x) => Some(U::g(x)) }
}
