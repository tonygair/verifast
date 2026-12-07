// SOUNDNESS (G254). As fn_ptr_alias.rs, inside an array, against a raw pointer type: [F; 2] and [*T; 2] are the same type to VeriFast.
#![allow(dead_code)]
type F = fn(u8);
fn use_it(_f: F) {}
/*@
type_pred_decl <Self>.foo: pred(i32);
pred A(x: i32) = x == 1;
pred_ctor B<T>()(x: i32) = x == 2;
type_pred_def <[F; 2]>.foo = A;
type_pred_def for<T> <[*T; 2]>.foo = B::<T>; //~should_fail
@*/
fn main() {}
