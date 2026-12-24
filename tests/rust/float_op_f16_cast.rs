// Ch28 F1: refused ("Type mismatch"): a float-to-integer cast is not modelled.
#![feature(f16)]
fn cast(x: f16) -> u16 { x as u16 }
fn main() {}
