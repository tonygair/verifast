// Datatypes with structs, tuples and projections that are accepted. For those that are refused, see datatype_in_struct.rs and any_in_struct.rs.

pub struct S<T> { a: T }
pub struct R<'a, T> { r: &'a T }
pub struct Buf<T, const N: usize> { b: [T; N] }
pub trait Tr { type A; }
pub type Fp<T> = fn(T) -> T;

// Recursive Rust enums, with the recursion in a type argument.
pub enum List<T> { Nil, Cons(T, Box<List<T>>) }
pub enum Expr { Lit(i32), Neg(S<Box<Expr>>), Many(Vec<Expr>) }
// Arrays, lifetimes, const arguments, references and fn pointers in type arguments.
pub enum Args<'a, T> { One(S<[T; 2]>), Two(R<'a, Option<[u8; 4]>>, Buf<T, 3>), Three(S<Fp<T>>), Four(S<&'static str>), Five(R<'static, u8>) }

/*@

inductive Plain = plain(S<u8>, (u8, bool), S<[u8; 4]>, S<(u8, [u16; 2])>);
inductive Param<T> = param(S<T>, S<S<T>>);
// Functions from structs that don't contain the datatype. A lifetime parameter or a const argument has no values.
inductive Lft<'a, T> = lft(R<'a, T>, fix(R<'a, u8>, bool));
inductive Const = const_(Buf<u8, 3>, fix(Buf<u8, 3>, bool), S<*u8>, S<&'static u8>, R<'static, u8>);
inductive FnPtr = fn_ptr(S<Fp<u8>>);
// Other datatypes without functions, predicates and `any`, also behind pointers.
inductive Other = other(S<Plain>, S<list<Plain>>, S<*Plain>, list<*S<Plain>>, std::option::Option<Plain>);
// The datatype itself, but not in a struct.
inductive Rec = rec_none | rec_list(list<Rec>) | rec_fix(fix(S<u8>, Rec));
// A pointer to a function from the datatype doesn't contain the function.
inductive ToFn = to_fn(*ToFn1);
inductive ToFn1 = to_fn1(fix(ToFn, bool));
inductive Proj<T> = proj_none(i32) | proj(S< <T as Tr>::A>);
// `any`, but not in the domain of a function.
inductive Any = any_(option<any>);

fix up(a: any) -> any { a }
fix cast_plain(x: Plain) -> any { up(x) }
fix cast_param<T>(x: option<S<T>>) -> any { up(x) }
fix cast_lft<'a, T>(x: option<R<'a, option<T>>>) -> any { up(x) }
fix cast_static(x: option<R<'static, u8>>) -> any { up(x) }
fix cast_const(x: option<Buf<u8, 3>>) -> any { up(x) }
fix cast_fn_ptr(x: option<S<Fp<u8>>>) -> any { up(x) }
fix cast_proj<T>(x: option< <T as Tr>::A>) -> any { up(x) }
fix cast_tuple(x: option<(u8, [S<u8>; 2])>) -> any { up(x) }
fix cast_any(x: Any) -> any { up(x) }

fix first(x: Plain) -> u8 { match x { plain(s, t, b, c) => s.a } }

lem first_plain(t: (u8, bool), b: S<[u8; 4]>, c: S<(u8, [u16; 2])>)
    req true;
    ens first(plain(S::<u8> { a: 7 }, t, b, c)) == 7;
{
}

@*/

// Without a use in a fn, VeriFast doesn't see the enums.
fn use_enums<'a>(_list: *const List<u8>, _expr: *const Expr, _args: *const Args<'a, u8>)
//@ req true;
//@ ens true;
{}

fn main() {}
