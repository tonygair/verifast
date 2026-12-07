// SOUNDNESS (G387). In ghost code, u8 and u16 count as the same type for values, and so do &T and &mut T, and all raw pointers. But they can have different
// associated types. So if a type has an associated type in its definition, its values at two such type arguments are not the same. Otherwise `false` follows.

pub enum One { Only }
pub trait Tr { type A; }
impl Tr for u8 { type A = bool; }
impl Tr for u16 { type A = One; }
impl<'a> Tr for &'a u8 { type A = bool; }
impl<'a> Tr for &'a mut u8 { type A = One; }
impl Tr for *const u8 { type A = bool; }
impl Tr for *mut u8 { type A = One; }

pub type FnStatic = fn(&'static u8);
pub type FnAny = for<'b> fn(&'b u8);

pub struct W<T: Tr> { a: T::A }
pub struct S<T> { s: T }
pub enum E<T: Tr> { N(i32), I(T::A) }

/*@

inductive I<T> = n(i32) | i(<T as Tr>::A);
inductive J<T> = j(list<I<T>>); // The associated type is in the definition of another datatype.
inductive K<T> = k(option<S<T>>);
inductive Values<T> = values(T, list<T>, *T);

lem one_struct(x: W<&'static mut u8>, y: W<&'static mut u8>)
    req true;
    ens x.a == y.a;
{
    match x.a { One::Only => {} }
    match y.a { One::Only => {} }
}

lem false_struct()
    req true;
    ens false;
{
    let x = W::<&'static u8> { a: true };
    let y = W::<&'static u8> { a: false };
    one_struct(x, y); //~should_fail
}

fix is_i(x: I<u16>) -> bool { match x { n(m) => false, i(a) => true } }

lem one_datatype(x: I<u16>, y: I<u16>)
    req is_i(x) == true &*& is_i(y) == true;
    ens x == y;
{
    match x { n(m) => {} i(a) => { match y { n(m) => {} i(b) => { match a { One::Only => {} } match b { One::Only => {} } } } } }
}

lem false_datatype()
    req true;
    ens false;
{
    let x = i::<u8>(true);
    let y = i::<u8>(false);
    one_datatype(x, y); //~should_fail
}

fix is_e(x: E<u16>) -> bool { match x { E::N(m) => false, E::I(a) => true } }

lem one_enum(x: E<u16>, y: E<u16>)
    req is_e(x) == true &*& is_e(y) == true;
    ens x == y;
{
    match x { E::N(m) => {} E::I(a) => { match y { E::N(m) => {} E::I(b) => { match a { One::Only => {} } match b { One::Only => {} } } } } }
}

lem false_enum()
    req true;
    ens false;
{
    let x = E::I::<u8>(true);
    let y = E::I::<u8>(false);
    one_enum(x, y); //~should_fail
}

fix i_mut(x: I<*mut u8>) -> bool { true }
fix i_const(x: I<*const u8>) -> bool { true }
fix i_unknown(x: I<*_>) -> bool { true }
fix j_u16(x: J<u16>) -> bool { true }
fix k_u16(x: K<u16>) -> bool { true }
fix list_u16(x: list<I<u16>>) -> bool { true }
fix fix_u16(f: fix(I<u16>, bool)) -> bool { true }
fix i_u8(x: I<u8>) -> bool { true }

lem const_mut(x: I<*const u8>) req true; ens true; {
    assert i_mut(x) == true; //~should_fail
}
lem unknown(x: I<*const u8>) req true; ens true; {
    assert i_unknown(x) == true; //~should_fail
}
lem nested(x: J<u8>) req true; ens true; {
    assert j_u16(x) == true; //~should_fail
}
lem in_struct(x: K<u8>) req true; ens true; {
    assert k_u16(x) == true; //~should_fail
}
lem in_list(x: list<I<u8>>) req true; ens true; {
    assert list_u16(x) == true; //~should_fail
}
lem in_fix() req true; ens true; {
    assert fix_u16(i_u8) == true; //~should_fail
}
// A lifetime that a fn pointer type itself binds is a part of the type: there can be an impl for each of these two.
fix i_fn_any(x: I<FnAny>) -> bool { true }
lem bound_lifetime(x: I<FnStatic>) req true; ens true; {
    assert i_fn_any(x) == true; //~should_fail
}

// Honest uses. If a type only has values of type T, then it is still enough that the values are the same.

fix list_i32(x: list<i32>) -> bool { true }
fix values_i32(x: Values<i32>) -> bool { true }
fix list_mut(x: list<*mut u8>) -> bool { true }
fix w_static(x: W<&'static u8>) -> bool { true }

lem ok<'a>(a: I<*const u8>, b: list<u8>, c: Values<u8>, d: list<*const u8>, e: W<&'a u8>)
    req true;
    ens true;
{
    assert i_const(a) == true;
    assert list_i32(b) == true;
    assert values_i32(c) == true;
    assert list_mut(d) == true;
    assert w_static(e) == true; // Lifetimes don't matter.
}

@*/

// Without a use in a fn, VeriFast doesn't see the enums.
fn use_enums(_x: *const One, _y: *const E<u8>, _z: *const E<u16>)
//@ req true;
//@ ens true;
{}

fn main() {}
