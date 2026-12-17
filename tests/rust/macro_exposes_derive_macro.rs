// SOUNDNESS (G348): as macro_exposes_attribute_macro.rs, with a derive macro. A derive of a name like Clone is refused too: where the macro is used, that name
// can mean another macro.

#[macro_export]
macro_rules! m { () => { #[derive(Clone)] pub struct S { path: u8 } } } //~should_fail

fn main() {}
