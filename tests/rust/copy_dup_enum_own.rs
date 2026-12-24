// Ch28 C1, must fail: a Copy enum with a user-defined own that is not duplicable (it holds a unique token). An enum's own is
// always that of its variants' fields (rust_parser.ml, own_pred_decls_for_enum), so VeriFast must not accept this definition.
#![allow(dead_code)]

#[derive(Clone, Copy)]
pub enum E { A(u32), B }

/*@

pred token(n: u32;);

pred <E>.own(t, v) = token(0);

@*/

fn main() {}
