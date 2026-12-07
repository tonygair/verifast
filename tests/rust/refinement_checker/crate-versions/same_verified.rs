// The same version in both. `foo::S` is a type and a constructor.
pub fn f() -> u8 { let r = foo::get(); r }
pub fn size() -> usize { let r = std::mem::size_of::<foo::S>(); r }
pub fn tr() -> u8 { let r = <u8 as foo::Tr>::f(); r }
pub fn s(x: u64) -> foo::S { let g = foo::S; g(x) }
pub fn s1() -> foo::S { let r = foo::S(1); r }
fn main() {}
