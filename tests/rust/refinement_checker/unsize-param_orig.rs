pub struct Inner<T: ?Sized> { pub count: u8, pub value: T }

pub fn array<'a>(a: &'a [u8; 4]) -> &'a [u8] { a }
pub fn in_struct<'a>(a: &'a Inner<[u8; 4]>) -> &'a Inner<[u8]> { a }
pub fn generic<'a, const N: usize>(a: &'a [u8; N]) -> &'a [u8] { a }

fn main() {}
