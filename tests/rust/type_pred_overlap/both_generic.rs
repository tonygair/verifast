// SOUNDNESS (G254). Neither of the two types is an instance of the other, but [*u8; 3] is an instance of both.
/*@
type_pred_decl <Self>.foo: pred(i32);
pred_ctor A<T>()(x: i32) = x == 1;
pred_ctor B<N>()(x: i32) = x == 2;
type_pred_def for<T> <[*T; 3]>.foo = A::<T>;
type_pred_def for<N> <[*u8; N]>.foo = B::<N>; //~should_fail
@*/
fn main() {}
