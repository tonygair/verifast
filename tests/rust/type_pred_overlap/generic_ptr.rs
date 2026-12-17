// SOUNDNESS (G254). A type predicate with a definition for each *T, and one for *u8. Only definitions for the same type were refused, so this was
// accepted, and A == B was used for *u8.
/*@
type_pred_decl <Self>.foo: pred(i32);
pred_ctor A<T>()(x: i32) = x == 1;
pred B(x: i32) = x == 2;
type_pred_def for<T> <*const T>.foo = A::<T>;
type_pred_def <*const u8>.foo = B; //~should_fail

pred holds<S>(x: i32) = <S>.foo(x);

lem blanket<T>()
    req true;
    ens holds::<*const T>(1);
{
    close A::<T>()(1);
    close holds::<*const T>(1);
}

lem boom()
    req true;
    ens false;
{
    blanket::<u8>();
    open holds::<*const u8>(1);
    open B(1);
}
@*/
fn main() {
    //@ boom();
    unsafe { *(8 as *mut u8) = 1; }
}
