// Ch28 F1: refused ("Floating-point operations are not supported"): a float-to-integer cast is not modelled.
fn to_int(x: f64) -> u64 { x as u64 }
fn main() {}
