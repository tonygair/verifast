// A crate foo and a module foo, without a path that both have.
mod foo { pub fn other() -> u8 { 1 } }
pub fn f() -> u8 { ::foo::get() }
pub fn g() -> u8 { crate::foo::other() }
fn main() {}
