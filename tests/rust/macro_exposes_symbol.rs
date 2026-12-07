// SOUNDNESS (G348): see macro_exposes_unsafe.rs. `forbid(unsafe_code)` does not see the attribute, so another crate can replace e.g. malloc.
#[macro_export]
macro_rules! m { ($f:ident) => { #[no_mangle] pub extern "C" fn $f() {} } } //~should_fail

fn main() {}
