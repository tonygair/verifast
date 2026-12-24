// Ch28 F1: refused ("Expression of arithmetic or pointer type expected"): no float operation is modelled.
#![feature(f16)]
fn lt(x: f16, y: f16) -> bool { x < y }
fn main() {}
