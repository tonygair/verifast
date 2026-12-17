// Definitions of a type predicate that do not overlap, and that the check for G254 must not refuse.
#![allow(dead_code)]

struct S1<T> { x: T }
struct S2<T> { x: T }
enum E1<T> { A(T) }
enum E2<T> { A(T) }

/*@
type_pred_decl <Self>.foo: pred(i32);
type_pred_decl <Self>.bar: pred(i32);

pred A0(x: i32) = x == 0;
pred_ctor A1<T>()(x: i32) = x == 1;
pred_ctor A2<T, N>()(x: i32) = x == 2;
pred_ctor A3<'a, T>()(x: i32) = x == 3;

type_pred_def <u8>.foo = A0;
type_pred_def <u16>.foo = A0;
type_pred_def <char>.foo = A0;
type_pred_def for<T> <*T>.foo = A1::<T>;
type_pred_def for<T> <[T]>.foo = A1::<T>;
type_pred_def for<T, N> <[T; N]>.foo = A2::<T, N>;
type_pred_def for<'a, T> <&'a T>.foo = A3::<'a, T>;
type_pred_def for<'a, T> <&'a mut T>.foo = A3::<'a, T>;
type_pred_def for<T> <S1<T>>.foo = A1::<T>;
type_pred_def for<T> <S2<T>>.foo = A1::<T>;
type_pred_def for<T> <E1<T>>.foo = A1::<T>;
type_pred_def for<T> <E2<T>>.foo = A1::<T>;

type_pred_def <*u8>.bar = A0; // Another type predicate
type_pred_def <*u16>.bar = A0;
type_pred_def <[u8; 2]>.bar = A0;
type_pred_def <[u8; 3]>.bar = A0;
type_pred_def for<T> <**T>.bar = A1::<T>;

lem use_them<T>()
    req <u8>.foo(?x) &*& <*T>.foo(?y) &*& <S1<u8>>.foo(?z);
    ens x == 0 &*& y == 1 &*& z == 1;
{
    open A0(x);
    open A1::<T>()(y);
    open A1::<u8>()(z);
}
@*/

// VeriFast only knows the enums that are used.
unsafe fn use_enums(_x: *const E1<u8>, _y: *const E2<u8>)
//@ req true;
//@ ens true;
{
}

fn main() {}
