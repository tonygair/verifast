// Array repeat expressions `[x; N]` whose length is a const parameter N: the array's elements are N copies of x,
// `Array_of_elems(repeat(nat_of_int(int_of_const(typeid(N))), x))`.

use std::mem::MaybeUninit;

/*@

// The first of n > 0 copies of x is x.
lem repeat_first<t>(n: i32, x: t)
    req 0 < n;
    ens nth(0, repeat(nat_of_int(n), x)) == x;
{
    match nat_of_int(n) { zero => { assert int_of_nat(nat_of_int(0)) == 0; } succ(m) => {} }
}

@*/

// The elements, for a Copy value.
unsafe fn repeat_elems<const N: usize>(x: u8) -> [u8; N]
//@ req true;
//@ ens Array_elems(result) == repeat(nat_of_int(int_of_const(typeid(N))), x);
{
    let a = [x; N];
    //@ Array_elems_Array_of_elems::<u8, N>(repeat(nat_of_int(int_of_const(typeid(N))), x));
    a
}

// For a generic Copy T.
unsafe fn repeat_generic<T: Copy, const N: usize>(x: T) -> [T; N]
//@ req true;
//@ ens Array_elems(result) == repeat(nat_of_int(int_of_const(typeid(N))), x);
{
    let a = [x; N];
    //@ Array_elems_Array_of_elems::<T, N>(repeat(nat_of_int(int_of_const(typeid(N))), x));
    a
}

// A caller's length: 3 copies.
unsafe fn repeat_three() -> [u8; 3]
//@ req true;
//@ ens Array_elems(result) == repeat(nat_of_int(3), 7) &*& length(Array_elems(result)) == 3;
{
    repeat_elems::<3>(7)
}

// A caller's length 0: no elements.
unsafe fn repeat_none() -> [u8; 0]
//@ req true;
//@ ens Array_elems(result) == [];
{
    repeat_elems::<0>(7)
}

// A constant operand of a type that is not Copy, as in `[const { MaybeUninit::uninit() }; N]` (Vec's IntoIter::next_chunk).
// The array is a local in memory: its N elements are there.
unsafe fn repeat_uninit_in_memory<T, const N: usize>() -> usize
//@ req true;
//@ ens result == int_of_const(typeid(N));
{
    let mut raw_ary = [const { MaybeUninit::<T>::uninit() }; N];
    let p = &raw mut raw_ary;
    //@ assert (p as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?es;
    N
}

// Each element is x: the first one, read through a pointer.
unsafe fn repeat_read_first<const N: usize>(x: u32) -> u32
//@ req 0 < int_of_const(typeid(N));
//@ ens result == x;
{
    let mut a = [x; N];
    let p = &raw mut a;
    //@ Array_elems_Array_of_elems::<u32, N>(repeat(nat_of_int(int_of_const(typeid(N))), x));
    //@ repeat_first(int_of_const(typeid(N)), x);
    //@ open array::<u32>(p as *u32, _, _);
    let y = *(p as *mut u32);
    //@ close array::<u32>(p as *u32, int_of_const(typeid(N)), _);
    y
}

// Must fail: the elements are copies of x, not of something else.
unsafe fn repeat_wrong_elem<const N: usize>(x: u8) -> [u8; N]
//@ req 0 < int_of_const(typeid(N));
//@ ens Array_elems(result) == repeat(nat_of_int(int_of_const(typeid(N))), x + 1); //~should_fail
{
    let a = [x; N];
    //@ Array_elems_Array_of_elems::<u8, N>(repeat(nat_of_int(int_of_const(typeid(N))), x));
    a
}

// Must fail: the length is N, not N + 1.
unsafe fn repeat_wrong_len<const N: usize>(x: u8) -> [u8; N]
//@ req true;
//@ ens length(Array_elems(result)) == int_of_const(typeid(N)) + 1; //~should_fail
{
    let a = [x; N];
    //@ Array_elems_Array_of_elems::<u8, N>(repeat(nat_of_int(int_of_const(typeid(N))), x));
    a
}

// Must fail: N may be 0, so there may be no first element to read.
unsafe fn repeat_read_first_empty<const N: usize>(x: u32) -> u32
//@ req true;
//@ ens true;
{
    let mut a = [x; N];
    let p = &raw mut a;
    let y = *(p as *mut u32); //~should_fail
    y
}

// Must fail: copying the value gives no ownership of the elements.
unsafe fn repeat_no_own<T, const N: usize>() -> [MaybeUninit<T>; N]
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <[std::mem::MaybeUninit<T>; N]>.own(t, result); //~should_fail
{
    [const { MaybeUninit::<T>::uninit() }; N]
}

fn main() {
    let _ = unsafe { repeat_three() };
    let _ = unsafe { repeat_none() };
}
