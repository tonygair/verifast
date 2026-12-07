// SOUNDNESS (G348): as macro_exposes_attribute_macro.rs, but another macro hands m the attribute, e.g. `$crate::m!(#[$crate::dep::at]);`.

#[macro_export]
macro_rules! m { ($($t:tt)*) => { $($t)* pub struct S { path: u8 } } } //~should_fail

fn main() {}
