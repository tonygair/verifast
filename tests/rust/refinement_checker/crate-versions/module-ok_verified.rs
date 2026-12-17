// A crate foo and a module foo, without a path that both have.
mod foo { pub fn other() -> u8 { 1 } }
pub fn f() -> u8 { let r = ::foo::get(); r }
pub fn g() -> u8 { let r = crate::foo::other(); r }
fn main() {}
