// SOUNDNESS (G288): the closure's `T` is the wrapper's, which is `U` here.
#![allow(non_snake_case)]

pub trait Tr {
    fn g(x: u8) -> u8;
}

pub fn wrapped<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    types__VeriFast_wrapper::<U, T>(o)
}

fn types__VeriFast_wrapper<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    o.map(|x| T::g(x))
}
