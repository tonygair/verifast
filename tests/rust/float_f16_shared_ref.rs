// Ch28 F1: refused ("Expressing the shared ownership of an f16 is not yet supported"): f16's share is not defined.
#![feature(f16)]
fn read(x: &f16) -> f16 { *x }
fn main() {}
