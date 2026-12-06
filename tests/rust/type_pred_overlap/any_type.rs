// SOUNDNESS (G254). A definition for every type overlaps with that for a struct.
struct S;
/*@
type_pred_decl <Self>.foo: pred(i32);
pred_ctor A<T>()(x: i32) = x == 1;
pred B(x: i32) = x == 2;
type_pred_def <S>.foo = B;
type_pred_def for<T> <T>.foo = A::<T>; //~should_fail
@*/
fn main() {}
