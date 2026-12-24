// SOUNDNESS: a local of an array type whose size may not fit in an isize. VeriFast verifies a fn whatever its instantiations, and
// rustc does not always refuse such a type: at -O this toolchain builds and runs a fn with an unused local of type [u8; usize::MAX].
// Laying out the local made an `array` chunk, and every chunk stands for a real allocation: the prelude's `array_inv`, `array__inv`
// and `points_to_limits`, and the trusted `size_of_array_in_memory`, say its size is at most isize::MAX and its end within limits. So
// every `ens false` below verified ("Detected an inconsistency after axiom instantiations", or after one ghost call); some lengths
// crashed VeriFast (Z.Overflow) or made it hang. Now laying out such a local is an error: "The size of an array of type ... must be
// known to fit in an isize". (MIR declares a fn's locals at its start; the error is at the fn.)

#![allow(dead_code)]
#![allow(unused_variables)]

// The return place of a fn is a local too, so these helpers need the fact.
unsafe fn gen<const N: usize>(x: u8) -> [u8; N]
//@ req int_of_const(typeid(N)) <= isize::MAX;
//@ ens true;
{
    loop {
        //@ inv true;
    }
}

unsafe fn pass<const N: usize>(x: u8, a: [u8; N]) -> [u8; N]
//@ req int_of_const(typeid(N)) <= isize::MAX;
//@ ens true;
{
    a
}

// The result of a call, at N = usize::MAX.
unsafe fn call_result() -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = gen::<{ usize::MAX }>(1);
    0
}

// The same with an array parameter passed on.
unsafe fn call_param(a: [u8; usize::MAX]) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = pass::<{ usize::MAX }>(1, a);
    0
}

// The result is not used: MIR still has a local of that type.
unsafe fn call_discarded() -> usize //~should_fail
//@ req true;
//@ ens false;
{
    gen::<{ usize::MAX }>(1);
    0
}

// No generics at all.
unsafe fn move_param(a: [u8; usize::MAX]) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = a;
    0
}

// A local that is declared and never used, then a lemma about every array chunk. Rustc -O builds this and it runs.
unsafe fn unused_local() -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b: [u8; usize::MAX];
    //@ array__inv::<u8>();
    9
}

// Each lemma that holds for every chunk.
unsafe fn with_array_inv(a: [u8; usize::MAX]) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = a;
    let p = &raw const b;
    //@ array_inv::<u8>();
    0
}

unsafe fn with_points_to_limits(a: [u8; usize::MAX]) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = a;
    let p = &raw const b;
    //@ points_to_limits(p);
    0
}

unsafe fn with_size_of_array_in_memory(a: [u8; usize::MAX]) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = a;
    let p = &raw const b;
    //@ size_of_array_in_memory(p);
    0
}

// isize::MAX bytes fit; isize::MAX + 1 do not (both used to crash VeriFast: Z.Overflow).
unsafe fn isize_max() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<{ usize::MAX >> 1 }>(1);
    0
}

unsafe fn isize_max_plus_one() -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = gen::<{ (usize::MAX >> 1) + 1 }>(1);
    0
}

// 2^60 - 1 bytes fit; this used to hang.
unsafe fn two_to_sixty() -> usize
//@ req true;
//@ ens false; //~should_fail
{
    let b = gen::<1152921504606846975>(1);
    0
}

// Elements bigger than one byte: 2^62 elements of 4 bytes.
unsafe fn gen32<const N: usize>(x: u32) -> [u32; N]
//@ req int_of_const(typeid(N)) * 4 <= isize::MAX;
//@ ens true;
{
    loop {
        //@ inv true;
    }
}

unsafe fn u32_elems() -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = gen32::<{ 1 << 62 }>(1);
    0
}

// A generic body whose precondition forces N up; its contract would hand `false` to a caller that has no big local.
unsafe fn forced<const N: usize>() -> usize //~should_fail
//@ req int_of_const(typeid(N)) == usize::MAX;
//@ ens false;
{
    let b: [u8; N];
    //@ array__inv::<u8>();
    7
}

// The callee does not know N, so its body is fine; the caller instantiates it at a size that does not fit (rustc -O builds this
// and runs it; the body could tell N == usize::MAX apart and do anything there).
unsafe fn unknown_n<const N: usize>() -> usize
//@ req true;
//@ ens result == 7;
{
    let b: [u8; N];
    if N == usize::MAX {
        //@ array__inv::<u8>();
        //@ assert false;
        return 9;
    }
    7
}

unsafe fn caller_no_big_local() -> usize
//@ req true;
//@ ens result == 7;
{
    unknown_n::<{ usize::MAX }>() //~should_fail
}

// A generic caller must pass the condition on: here it does not know it.
unsafe fn generic_caller<const M: usize>() -> usize
//@ req true;
//@ ens result == 7;
{
    unknown_n::<M>() //~should_fail
}

// A const parameter of an impl: a static call is routed to the impl's fn, so the call checks its condition.
trait Tr {
    unsafe fn m(x: u8) -> usize;
    //@ req true;
    //@ ens result <= isize::MAX;
}

struct S<const N: usize>;

impl<const N: usize> Tr for S<N> {
    unsafe fn m(x: u8) -> usize
    //@ req true;
    //@ ens result <= isize::MAX;
    {
        let b: [u8; N];
        N
    }
}

unsafe fn impl_const_caller() -> usize
//@ req true;
//@ ens result <= isize::MAX;
{
    <S<{ usize::MAX }> as Tr>::m(0) //~should_fail
}

unsafe fn impl_const_caller_small() -> usize
//@ req true;
//@ ens result <= isize::MAX;
{
    <S<16> as Tr>::m(0)
}

// A generic element type of unknown size.
struct Big { x: [u8; 4096] }

unsafe fn gen_t<T, const N: usize>() -> [T; N]
//@ req int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
//@ ens true;
{
    loop {
        //@ inv true;
    }
}

unsafe fn big_elems<const N: usize>() -> usize //~should_fail
//@ req int_of_const(typeid(N)) == 1 << 62 &*& std::mem::size_of::<Big>() >= 4;
//@ ens false;
{
    let b = gen_t::<Big, N>();
    let p = &raw const b;
    //@ array_inv::<Big>();
    0
}

// An array field of a struct local, and of a tuple local.
struct W<const N: usize> { a: [u8; N] }
//@ pred<N> <W<N>>.own(t, w) = true;

unsafe fn struct_field(w: W<{ usize::MAX }>) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let v = w;
    0
}

unsafe fn tuple_field(a: ([u8; usize::MAX], u8)) -> usize //~should_fail
//@ req true;
//@ ens false;
{
    let b = a;
    let p = &raw const b;
    //@ array_inv::<u8>();
    0
}

fn main() {}
