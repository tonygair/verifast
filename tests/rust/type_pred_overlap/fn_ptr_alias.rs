// SOUNDNESS (G254). Two fn pointer types, named by type aliases, each with its own definition. They have different typeids, but the check for G254 does not work that out, so it refuses this.
#![allow(dead_code)]
type F = fn(u8);
type G = fn(u16) -> u8;
fn use_them(_f: F, _g: G) {}
/*@
type_pred_decl <Self>.foo: pred(i32);
pred A(x: i32) = x == 1;
pred B(x: i32) = x == 2;
type_pred_def <F>.foo = A;
type_pred_def <G>.foo = B; //~should_fail
@*/
fn main() {}
