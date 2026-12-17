pub struct Inner<T: ?Sized> { pub count: u8, pub value: T }

pub fn array<'a>(a: &'a [u8; 4]) -> &'a [u8] { a }
pub fn in_struct<'a>(a: &'a Inner<[u8; 4]>) -> &'a Inner<[u8]> { a }
// Only the const parameter has another name.
pub fn generic<'a, const M: usize>(a: &'a [u8; M]) -> &'a [u8] { a }

fn main() {}
