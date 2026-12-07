// The same version in both. `foo::S` is a type and a constructor.
pub fn f() -> u8 { foo::get() }
pub fn size() -> usize { std::mem::size_of::<foo::S>() }
pub fn tr() -> u8 { <u8 as foo::Tr>::f() }
pub fn s(x: u64) -> foo::S { let g = foo::S; let r = g(x); r }
pub fn s1() -> foo::S { foo::S(1) }
fn main() {}
