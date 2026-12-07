// `foo` and `foo_old` are two versions of one crate. Their items have the same paths.
pub fn f() -> u8 { foo_old::get() }
fn main() {}
