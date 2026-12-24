// Ch28 F1: refused. f16 is the opaque struct std::f16::F16, but `==` on it is a float comparison (false for a NaN), not the structural
// equality of a struct: "Floating-point operations are not supported".
#![feature(f16)]
fn eq(x: f16, y: f16) -> bool { x == y }
fn main() {}
