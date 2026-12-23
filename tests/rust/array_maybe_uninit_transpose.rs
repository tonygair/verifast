// The specs of `[MaybeUninit<T>; N]::transpose` and `core::array::IntoIter::new_unchecked` (bin/rust/std/lib.rsspec), as Vec's
// IntoIter::next_chunk uses them.
#![feature(maybe_uninit_uninit_array_transpose)]
#![feature(array_into_iter_constructors)]

use std::mem::MaybeUninit;

/*@

lem length_map<a, b>(f: fix(a, b), xs: list<a>)
    req true;
    ens length(map(f, xs)) == length(xs);
{
    match xs { nil => {} cons(x, xs0) => { length_map(f, xs0); } }
}

@*/

// Every element is initialized: the result holds the array of their values.
unsafe fn transpose_init(x: u8, y: u8) -> [u8; 2]
//@ req true;
//@ ens Array_elems(result) == [x, y];
{
    let a = [MaybeUninit::new(x), MaybeUninit::new(y)];
    let m = a.transpose();
    m.assume_init()
}

// For a generic T and N, given that every element is initialized.
unsafe fn transpose_generic<T, const N: usize>(a: [MaybeUninit<T>; N]) -> [T; N]
//@ req forall(Array_elems(a), std::mem::MaybeUninit_is_init) == true &*& length(Array_elems(a)) == int_of_const(typeid(N));
//@ ens Array_elems(result) == map(std::mem::MaybeUninit_value, Array_elems(a));
{
    let m = a.transpose();
    let r = m.assume_init();
    //@ length_map(std::mem::MaybeUninit_value, Array_elems(a));
    //@ Array_elems_Array_of_elems::<T, N>(map(std::mem::MaybeUninit_value, Array_elems(a)));
    r
}

// An iterator over the owned elements a[start..end].
unsafe fn iter_range<T, const N: usize>(a: [MaybeUninit<T>; N], start: usize, end: usize) -> std::array::IntoIter<T, N>
//@ req thread_token(?t) &*& start <= end &*& end <= int_of_const(typeid(N)) &*& foreach(take(end - start, drop(start, Array_elems(a))), std::mem::MaybeUninit_init_own::<T>(t));
//@ ens thread_token(t) &*& <std::array::IntoIter<T, N>>.own(t, result);
{
    std::array::IntoIter::new_unchecked(a, start..end)
}

// An empty range: nothing to own.
unsafe fn iter_empty<T, const N: usize>(a: [MaybeUninit<T>; N]) -> std::array::IntoIter<T, N>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::array::IntoIter<T, N>>.own(t, result);
{
    //@ close foreach(nil, std::mem::MaybeUninit_init_own::<T>(t));
    std::array::IntoIter::new_unchecked(a, 0..0)
}

// Must fail: an element that is not initialized gives no value.
unsafe fn transpose_uninit(x: u8) -> [u8; 2]
//@ req true;
//@ ens true;
{
    let a = [MaybeUninit::new(x), MaybeUninit::uninit()];
    let m = a.transpose();
    m.assume_init() //~should_fail
}

// Must fail: the result is the array of the elements' values, not another one.
unsafe fn transpose_wrong(x: u8, y: u8) -> [u8; 2]
//@ req true;
//@ ens Array_elems(result) == [y, x]; //~should_fail
{
    let a = [MaybeUninit::new(x), MaybeUninit::new(y)];
    let m = a.transpose();
    m.assume_init()
}

// Must fail: the range must be within the array.
unsafe fn iter_past_end<T, const N: usize>(a: [MaybeUninit<T>; N]) -> std::array::IntoIter<T, N>
//@ req thread_token(?t) &*& int_of_const(typeid(N)) < usize::MAX;
//@ ens thread_token(t) &*& <std::array::IntoIter<T, N>>.own(t, result);
{
    //@ close foreach(nil, std::mem::MaybeUninit_init_own::<T>(t));
    std::array::IntoIter::new_unchecked(a, int_of_const_n::<N>()..int_of_const_n::<N>() + 1) //~should_fail
}

unsafe fn int_of_const_n<const N: usize>() -> usize
//@ req int_of_const(typeid(N)) < usize::MAX;
//@ ens result == int_of_const(typeid(N));
//@ on_unwind_ens false;
{
    N
}

// Must fail: the range must be canonical (start <= end).
unsafe fn iter_backwards<T, const N: usize>(a: [MaybeUninit<T>; N]) -> std::array::IntoIter<T, N>
//@ req thread_token(?t) &*& 2 <= int_of_const(typeid(N));
//@ ens thread_token(t) &*& <std::array::IntoIter<T, N>>.own(t, result);
{
    //@ close foreach(nil, std::mem::MaybeUninit_init_own::<T>(t));
    std::array::IntoIter::new_unchecked(a, 2..1) //~should_fail
}

// Must fail: the elements in the range must be initialized and owned.
unsafe fn iter_unowned<T, const N: usize>(a: [MaybeUninit<T>; N]) -> std::array::IntoIter<T, N>
//@ req thread_token(?t) &*& 1 <= int_of_const(typeid(N));
//@ ens thread_token(t) &*& <std::array::IntoIter<T, N>>.own(t, result);
{
    std::array::IntoIter::new_unchecked(a, 0..1) //~should_fail
}

fn main() {
    let _ = unsafe { transpose_init(1, 2) };
}
