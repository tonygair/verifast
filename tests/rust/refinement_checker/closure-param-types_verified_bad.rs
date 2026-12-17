// SOUNDNESS (G288): here `T` is the second type param.
pub trait Tr {
    fn g(x: u8) -> u8;
}

pub fn types<U: Tr, T: Tr>(o: Option<u8>) -> Option<u8> {
    o.map(|x| T::g(x))
}
