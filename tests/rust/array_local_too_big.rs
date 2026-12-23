// SOUNDNESS: a local of an array type whose size does not fit in an isize. Rustc refuses such a type ("values of the type ... are
// too big for the target architecture"), but VeriFast verifies a fn whatever rustc would say about it. Laying out the local used to
// assume that a non-null address with room for the whole object after it exists, which is false for such a size: every `ens false`
// below verified ("Detected an inconsistency after axiom instantiations"). Some lengths crashed VeriFast (Z.Overflow) or made it hang.
// Now each `ens false` fails on the postcondition.

#![allow(dead_code)]

unsafe fn gen<const N: usize>(x: u8) -> [u8; N]
//@ req true;
//@ ens true;
{
    loop {
        //@ inv true;
    }
}

unsafe fn pass<const N: usize>(x: u8, a: [u8; N]) -> [u8; N]
//@ req true;
//@ ens true;
{
    a
}

// The result of a call, at N = usize::MAX.
unsafe fn call_result() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<{ usize::MAX }>(1);
    0
}

// The same with an array parameter passed on.
unsafe fn call_param(a: [u8; usize::MAX]) -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = pass::<{ usize::MAX }>(1, a);
    0
}

// The result is not used: MIR still has a local of that type.
unsafe fn call_discarded() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    gen::<{ usize::MAX }>(1);
    0
}

// No generics at all.
unsafe fn move_param(a: [u8; usize::MAX]) -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = a;
    0
}

// isize::MAX bytes fit, isize::MAX + 1 do not; both used to crash VeriFast (Z.Overflow).
unsafe fn isize_max() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<{ usize::MAX >> 1 }>(1);
    0
}

unsafe fn isize_max_plus_one() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<{ (usize::MAX >> 1) + 1 }>(1);
    0
}

// 2^60 - 1 bytes: used to hang.
unsafe fn two_to_sixty() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<1152921504606846975>(1);
    0
}

// Elements bigger than one byte: 2^62 elements of 4 bytes.
unsafe fn gen32<const N: usize>(x: u32) -> [u32; N]
//@ req true;
//@ ens true;
{
    loop {
        //@ inv true;
    }
}

unsafe fn u32_elems() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen32::<{ 1 << 62 }>(1);
    0
}

// A generic body whose precondition forces N up: otherwise its contract would hand `false` to a caller that has no big local.
unsafe fn forced<const N: usize>() -> usize
//@ req int_of_const(typeid(N)) == usize::MAX;
//@ ens false; //~should_fail
{
    let b = gen::<N>(1);
    0
}

// An array field of a struct local.
struct W<const N: usize> { a: [u8; N] }
//@ pred<N> <W<N>>.own(t, w) = true;

unsafe fn struct_field(w: W<{ usize::MAX }>) -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let v = w;
    0
}

fn main() {}
