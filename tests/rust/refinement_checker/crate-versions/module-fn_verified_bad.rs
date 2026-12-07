// SOUNDNESS (G328): `foo::get` can be a fn of the crate foo or of the module foo.
mod foo { pub fn get() -> u8 { 1 } }
pub fn f() -> u8 { crate::foo::get() }
pub fn g() -> u8 { crate::foo::get() }
fn main() {}
