#![allow(non_snake_case)]

pub trait Tr {
    fn g(x: u8) -> u8;
}

pub fn wrapped<T: Tr, U: Tr>(o: Option<u8>) -> Option<u8> {
    match o { None => None, Some(x) => Some(T::g(x)) }
}
