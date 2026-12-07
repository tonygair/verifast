// SOUNDNESS (G348): as macro_exposes_symbol.rs, but the macro puts the name of the attribute together when it is used.
#![feature(macro_metavar_expr_concat)]

#[macro_export]
macro_rules! m { ($f:ident) => { #[${concat(no_, mangle)}] pub extern "C" fn $f() {} } } //~should_fail

fn main() {}
