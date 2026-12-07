// SOUNDNESS (G348): m only has the word `include` as the name of a field, but n takes it apart and uses it as the name of a macro.

#[macro_export]
macro_rules! n { ($x:ident . $i:ident) => { $i!("/part.rs") } }

#[macro_export]
macro_rules! m { () => { $crate::n!(x.include) } } //~should_fail

fn main() {}
