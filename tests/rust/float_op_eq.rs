// Ch28 F1: refused ("Floating-point operations are not supported"): `x == x` is false for a NaN, so float equality must not be
// VeriFast's equality.
fn eq_self(x: f64) -> bool { x == x }
fn main() {}
