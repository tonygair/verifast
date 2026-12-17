// The copy calls the wrapper fn of the crate foo. The one of the module foo was inlined.
#![allow(non_snake_case, dead_code)]
mod foo { fn k__VeriFast_wrapper(x: u8) -> u8 { x ^ 1 } }
pub fn f(x: u8) -> u8 { ::foo::k__VeriFast_wrapper(x) }
fn main() {}
