// SOUNDNESS (G254). As fn_ptr_alias.rs, as the type argument of a struct behind a pointer.
#![allow(dead_code)]
type F = fn(u8);
type G = fn(u16) -> u8;
struct W<T> { v: T }
fn use_them(_f: F, _g: G) {}
/*@
type_pred_decl <Self>.foo: pred(i32);
pred A(x: i32) = x == 1;
pred B(x: i32) = x == 2;
type_pred_def <*W<F>>.foo = A;
type_pred_def <*W<G>>.foo = B; //~should_fail
@*/
fn main() {}
