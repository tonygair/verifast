// verifast_options{ignore_unwind_paths}

// slice::from_raw_parts_mut gives a new pointer, and the elements move to it until the new slice ends (G235). Each bad_ fn is undefined behavior, or
// claims something that is false, and is refused. The ok_ fn next to it differs only in that, and is accepted. The last part has known gaps.

use std::slice::from_raw_parts_mut;

unsafe fn fill(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> ?ws;
{
}

// ---- The old pointer and the new slice

unsafe fn ok_old_after_end(x: *mut u8, n: usize)
//@ req x[..n] |-> ?vs &*& slice_ptr_valid::<u8>(x, n) == true &*& 0 < n;
//@ ens x[..n] |-> ?ws;
{
    let a = from_raw_parts_mut(x, n);
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, n);
    //@ open array::<u8>(x, n, _);
    *x = 9;
    //@ close array::<u8>(x, n, _);
}

unsafe fn bad_old_before_end(x: *mut u8, n: usize)
//@ req x[..n] |-> ?vs &*& slice_ptr_valid::<u8>(x, n) == true &*& 0 < n;
//@ ens true;
{
    let a = from_raw_parts_mut(x, n);
    //@ open array::<u8>(a as *u8, n, _);
    *x = 9; //~should_fail
    //@ close array::<u8>(a as *u8, n, _);
    fill(a);
    std::process::abort();
}

unsafe fn bad_new_after_end(x: *mut u8, n: usize)
//@ req x[..n] |-> ?vs &*& slice_ptr_valid::<u8>(x, n) == true &*& 0 < n;
//@ ens true;
{
    let a = from_raw_parts_mut(x, n);
    //@ end_slice_mut::<u8>(a as *u8, x, n);
    //@ open array::<u8>(x, n, _);
    *x = 9;
    //@ close array::<u8>(x, n, _);
    fill(a); //~should_fail
    std::process::abort();
}

unsafe fn ok_twice(x: *mut u8)
//@ req x[..4] |-> ?vs &*& slice_ptr_valid::<u8>(x, 4) == true;
//@ ens x[..4] |-> ?ws;
{
    let a = from_raw_parts_mut(x, 4);
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, 4);
    let b = from_raw_parts_mut(x, 4);
    fill(b);
    //@ end_slice_mut::<u8>(b as *u8, x, 4);
}

unsafe fn bad_twice(x: *mut u8)
//@ req x[..4] |-> ?vs &*& slice_ptr_valid::<u8>(x, 4) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 4);
    let b = from_raw_parts_mut(x, 4); //~should_fail
    fill(b);
    fill(a);
    std::process::abort();
}

unsafe fn ok_no_overlap(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 3) == true &*& slice_ptr_valid::<u8>(x + 2, 1) == true;
//@ ens x[..3] |-> ?ws;
{
    //@ array_split::<u8>(x, 2);
    let a = from_raw_parts_mut(x, 2);
    let b = from_raw_parts_mut(x.add(2), 1);
    fill(b);
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, 2);
    //@ end_slice_mut::<u8>(b as *u8, x + 2, 1);
    //@ array_join::<u8>(x);
}

unsafe fn bad_overlap(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 3) == true &*& slice_ptr_valid::<u8>(x + 1, 2) == true;
//@ ens true;
{
    //@ array_split::<u8>(x, 2);
    let a = from_raw_parts_mut(x, 2);
    let b = from_raw_parts_mut(x.add(1), 2); //~should_fail
    fill(b);
    fill(a);
    std::process::abort();
}

unsafe fn ok_inner_first(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens x[..1] |-> vs;
{
    let a = from_raw_parts_mut(x, 1);
    let q = a as *mut [u8] as *mut u8;
    let b = from_raw_parts_mut(q, 1);
    //@ end_slice_mut::<u8>(b as *u8, q, 1);
    //@ end_slice_mut::<u8>(a as *u8, x, 1);
}

unsafe fn bad_outer_first(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 1);
    let q = a as *mut [u8] as *mut u8;
    let b = from_raw_parts_mut(q, 1);
    //@ end_slice_mut::<u8>(a as *u8, x, 1); //~should_fail
    std::process::abort();
}

// ---- One element ends before the others

unsafe fn ok_split(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 3) == true;
//@ ens x[..3] |-> ?ws;
{
    let a = from_raw_parts_mut(x, 3);
    let q = a as *mut [u8] as *mut u8;
    //@ array_split::<u8>(q, 1);
    //@ slice_mut_ends_split::<u8>(q, x, 3, 1);
    //@ end_slice_mut::<u8>(q, x, 1);
    //@ open array::<u8>(x, 1, _);
    *x = 9;
    //@ close array::<u8>(x, 1, _);
    //@ open array::<u8>(q + 1, 2, _);
    *q.add(1) = 1;
    //@ close array::<u8>(q + 1, 2, _);
    //@ end_slice_mut::<u8>(q + 1, x + 1, 2);
    //@ array_join::<u8>(x);
}

unsafe fn bad_split_other_part(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 3) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 3);
    let q = a as *mut [u8] as *mut u8;
    //@ array_split::<u8>(q, 1);
    //@ slice_mut_ends_split::<u8>(q, x, 3, 1);
    //@ end_slice_mut::<u8>(q, x, 1);
    //@ open array::<u8>(x, 1, _);
    *x = 9;
    //@ open array::<u8>(q + 1, 2, _);
    *q = 1; //~should_fail
    std::process::abort();
}

unsafe fn ok_whole_before(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 2);
    fill(a);
    let n = a.len();
    let q = a.as_mut_ptr();
    //@ open slice_mut_ends::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(a as *u8, 2, _);
    //@ end_ref_mut::<u8>(a as *u8);
    *x = 9;
    std::process::abort();
}

unsafe fn bad_whole_after(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(a as *u8, 2, _);
    //@ end_ref_mut::<u8>(a as *u8);
    *x = 9;
    fill(a); //~should_fail
    std::process::abort();
}

unsafe fn bad_len_after(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(a as *u8, 2, _);
    //@ end_ref_mut::<u8>(a as *u8);
    *x = 9;
    let n = a.len(); //~should_fail
    std::process::abort();
}

unsafe fn bad_as_mut_ptr_after(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(a as *u8, 2, _);
    //@ end_ref_mut::<u8>(a as *u8);
    *x = 9;
    let q = a.as_mut_ptr(); //~should_fail
    std::process::abort();
}

// ---- The new pointer has the same address, but it is not the same pointer

unsafe fn ok_same_address(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens x[..1] |-> vs;
{
    let a = from_raw_parts_mut(x, 1);
    //@ assert a as *u8 as usize == x as usize;
    //@ end_slice_mut::<u8>(a as *u8, x, 1);
}

unsafe fn bad_same_pointer(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 1);
    //@ assert a as *u8 == x; //~should_fail
    std::process::abort();
}

unsafe fn ok_compare_then_new(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 1);
    let q = a as *mut [u8] as *mut u8;
    if q == x {
        //@ open array::<u8>(a as *u8, 1, _);
        *q = 1;
        *q = 2;
        std::process::abort();
    }
    std::process::abort();
}

unsafe fn bad_compare_then_old(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 1);
    let q = a as *mut [u8] as *mut u8;
    if q == x {
        //@ open array::<u8>(a as *u8, 1, _);
        *x = 1; //~should_fail
        *q = 2;
        std::process::abort();
    }
    std::process::abort();
}

// Two slices side by side: each can only be used through its own pointer.
unsafe fn ok_neighbours(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true &*& slice_ptr_valid::<u8>(x + 1, 1) == true;
//@ ens true;
{
    //@ array_split::<u8>(x, 1);
    let a = from_raw_parts_mut(x, 1);
    let b = from_raw_parts_mut(x.add(1), 1);
    let q = a as *mut [u8] as *mut u8;
    let s = b as *mut [u8] as *mut u8;
    //@ open array::<u8>(b as *u8, 1, _);
    if q.wrapping_add(1) == s {
        *s = 2;
        std::process::abort();
    }
    std::process::abort();
}

unsafe fn bad_neighbours_compared(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true &*& slice_ptr_valid::<u8>(x + 1, 1) == true;
//@ ens true;
{
    //@ array_split::<u8>(x, 1);
    let a = from_raw_parts_mut(x, 1);
    let b = from_raw_parts_mut(x.add(1), 1);
    let q = a as *mut [u8] as *mut u8;
    let s = b as *mut [u8] as *mut u8;
    //@ open array::<u8>(b as *u8, 1, _);
    if q.wrapping_add(1) == s {
        *q.wrapping_add(1) = 2; //~should_fail
        std::process::abort();
    }
    std::process::abort();
}

unsafe fn bad_neighbours_joined(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true &*& slice_ptr_valid::<u8>(x + 1, 1) == true;
//@ ens true;
{
    //@ array_split::<u8>(x, 1);
    let a = from_raw_parts_mut(x, 1);
    let b = from_raw_parts_mut(x.add(1), 1);
    //@ assert (a as *u8 + 1) as usize == b as *u8 as usize;
    //@ array_join::<u8>(a as *u8); //~should_fail
    std::process::abort();
}

// ---- The pointer has to be valid, also for an empty slice

unsafe fn ok_aligned(x: *mut u16)
//@ req x[..1] |-> ?vs &*& x as usize != 0 &*& x as usize % std::mem::align_of::<u16>() == 0;
//@ ens x[..1] |-> vs;
{
    let a = from_raw_parts_mut(x, 1);
    //@ end_slice_mut::<u16>(a as *u16, x, 1);
}

unsafe fn bad_misaligned(x: *mut u16)
//@ req x[..1] |-> ?vs &*& x as usize != 0 &*& x as usize % std::mem::align_of::<u16>() == 1;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 1); //~should_fail
    std::process::abort();
}

unsafe fn ok_empty_not_null(x: *mut u8)
//@ req x[..0] |-> ?vs &*& x as usize != 0 &*& x as usize % std::mem::align_of::<u8>() == 0;
//@ ens x[..0] |-> vs;
{
    let a = from_raw_parts_mut(x, 0);
    //@ end_slice_mut::<u8>(a as *u8, x, 0);
}

unsafe fn bad_empty_null(x: *mut u8)
//@ req x[..0] |-> ?vs &*& x as usize == 0 &*& x as usize % std::mem::align_of::<u8>() == 0;
//@ ens true;
{
    let a = from_raw_parts_mut(x, 0); //~should_fail
    std::process::abort();
}

unsafe fn ok_empty_twice(x: *mut u8)
//@ req x[..0] |-> ?vs &*& slice_ptr_valid::<u8>(x, 0) == true;
//@ ens x[..0] |-> vs;
{
    //@ open array::<u8>(x, 0, vs);
    //@ close array::<u8>(x, 0, vs);
    //@ close array::<u8>(x, 0, vs);
    let a = from_raw_parts_mut(x, 0);
    let b = from_raw_parts_mut(x, 0);
    //@ end_slice_mut::<u8>(a as *u8, x, 0);
    //@ end_slice_mut::<u8>(b as *u8, x, 0);
    //@ open array::<u8>(x, 0, _);
}

unsafe fn bad_empty_false(x: *mut u8)
//@ req x[..0] |-> ?vs &*& slice_ptr_valid::<u8>(x, 0) == true;
//@ ens false; //~should_fail
{
    let a = from_raw_parts_mut(x, 0);
    //@ end_slice_mut::<u8>(a as *u8, x, 0);
    //@ leak array::<u8>(x, 0, _);
}

unsafe fn bad_false<T>(x: *mut T, n: usize)
//@ req x[..n] |-> ?vs &*& slice_ptr_valid::<T>(x, n) == true;
//@ ens false; //~should_fail
{
    let a = from_raw_parts_mut(x, n);
    //@ end_slice_mut::<T>(a as *T, x, n);
    //@ leak array::<T>(x, n, _);
}

// ---- Elements of size zero

unsafe fn ok_zero_sized(x: *mut (), y: *mut ())
//@ req x[..1] |-> ?vs &*& y[..1] |-> ?ws &*& slice_ptr_valid::<()>(x, 1) == true &*& slice_ptr_valid::<()>(y, 1) == true &*& x as usize != y as usize;
//@ ens x[..1] |-> vs &*& y[..1] |-> ws;
{
    let a = from_raw_parts_mut(x, 1);
    let b = from_raw_parts_mut(y, 1);
    //@ assert a as *() != b as *();
    //@ end_slice_mut::<()>(a as *(), x, 1);
    //@ end_slice_mut::<()>(b as *(), y, 1);
}

unsafe fn bad_zero_sized_two_false(x: *mut (), y: *mut ())
//@ req x[..1] |-> ?vs &*& y[..1] |-> ?ws &*& slice_ptr_valid::<()>(x, 1) == true &*& slice_ptr_valid::<()>(y, 1) == true &*& x as usize != y as usize;
//@ ens false; //~should_fail
{
    let a = from_raw_parts_mut(x, 1);
    let b = from_raw_parts_mut(y, 1);
    //@ assert a as *() != b as *();
    //@ end_slice_mut::<()>(a as *(), x, 1);
    //@ end_slice_mut::<()>(b as *(), y, 1);
    //@ leak x[..1] |-> _ &*& y[..1] |-> _;
}

unsafe fn bad_zero_sized_false(x: *mut ())
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<()>(x, 2) == true;
//@ ens false; //~should_fail
{
    let a = from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<()>(a as *(), x, 2);
    //@ open slice_mut_ends::<()>(a as *() + 1, x + 1, 1);
    //@ open slice_mut_ends::<()>(a as *() + 2, x + 2, 0);
    //@ open array::<()>(a as *(), 2, _);
    //@ open array::<()>(a as *() + 1, 1, _);
    //@ points_to_limits::<()>(a as *());
    //@ end_ref_mut::<()>(a as *());
    //@ points_to_limits::<()>(x);
    //@ leak ref_mut_end_token::<()>(_, _) &*& *(a as *() + 1) |-> _ &*& *x |-> _ &*& array::<()>(_, _, _);
}

// ---- The memory goes away

unsafe fn ok_local()
//@ req true;
//@ ens true;
{
    let mut v: u8 = 5;
    let x = &raw mut v;
    //@ points_to_limits::<u8>(x);
    //@ div_rem_nonneg(x as usize, 1);
    //@ close array::<u8>(x + 1, 0, _);
    //@ close array::<u8>(x, 1, _);
    let a = from_raw_parts_mut(x, 1);
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, 1);
    //@ open array::<u8>(x, 1, _);
    //@ open array::<u8>(x + 1, 0, _);
}

unsafe fn bad_local_gone()
//@ req true;
//@ ens true;
{
    let a: &mut [u8];
    {
        let mut v: u8 = 5;
        let x = &raw mut v;
        //@ points_to_limits::<u8>(x);
        //@ div_rem_nonneg(x as usize, 1);
        //@ close array::<u8>(x + 1, 0, _);
        //@ close array::<u8>(x, 1, _);
        a = from_raw_parts_mut(x, 1);
        //@ end_slice_mut::<u8>(a as *u8, x, 1);
        //@ open array::<u8>(x, 1, _);
        //@ open array::<u8>(x + 1, 0, _);
    }
    fill(a); //~should_fail
    std::process::abort();
}

unsafe fn give_up(x: *mut u8)
//@ req x[..1] |-> ?vs;
//@ ens true;
{
    //@ leak x[..1] |-> _;
}

unsafe fn ok_static_kept(x: *mut u8) -> &'static mut [u8]
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens (result as *u8)[..1] |-> ?ws;
{
    let a: &'static mut [u8] = from_raw_parts_mut(x, 1);
    //@ leak slice_mut_ends::<u8>(_, _, _);
    a
}

unsafe fn bad_static_given_up(x: *mut u8) -> &'static mut [u8]
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 1) == true;
//@ ens (result as *u8)[..1] |-> ?ws; //~should_fail
{
    let a: &'static mut [u8] = from_raw_parts_mut(x, 1);
    //@ end_slice_mut::<u8>(a as *u8, x, 1);
    give_up(x);
    a
}

// ---- A slice that is lent for a lifetime

unsafe fn into_slice<'a, T: 'a>(x: *mut T, n: usize) -> &'a mut [T]
//@ req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<T>(t, x, n)) &*& [?q]lifetime_token('a) &*& slice_ptr_valid::<T>(x, n) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t, result as *T, n)) &*& result.len() == n;
{
    //@ lend_slice_begin::<'a, T>(t, x, n);
    let a = from_raw_parts_mut(x, n);
    //@ lend_slice_end::<'a, T>(t, x, a as *T, n);
    a
}

unsafe fn bad_into_slice_twice<'a, T: 'a>(x: *mut T, n: usize)
//@ req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<T>(t, x, n)) &*& [?q]lifetime_token('a) &*& slice_ptr_valid::<T>(x, n) == true;
//@ ens true;
{
    let a = into_slice/*@::<'a, T>@*/(x, n);
    let b = into_slice/*@::<'a, T>@*/(x, n); //~should_fail
    std::process::abort();
}

unsafe fn ok_lent_old_before<'a>(x: *mut u8, n: usize)
//@ req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<u8>(t, x, n)) &*& [?q]lifetime_token('a) &*& slice_ptr_valid::<u8>(x, n) == true &*& 0 < n;
//@ ens true;
{
    //@ lend_slice_begin::<'a, u8>(t, x, n);
    //@ open array::<u8>(x, n, _);
    *x = 1;
    std::process::abort();
}

unsafe fn bad_lent_old_after<'a>(x: *mut u8, n: usize)
//@ req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<u8>(t, x, n)) &*& [?q]lifetime_token('a) &*& slice_ptr_valid::<u8>(x, n) == true &*& 0 < n;
//@ ens true;
{
    let a = into_slice/*@::<'a, u8>@*/(x, n);
    *x = 1; //~should_fail
    std::process::abort();
}

// ---- A slice that is lent from a struct, as by slice::IterMut::as_mut_slice

struct It<T> { ptr: *mut T, n: usize }

/*@
pred_ctor self_part<T>(s: *It<T>, v: It<T>)() = *s |-> v;
pred_ctor it_fbc<T>(a: lifetime_t, t: thread_id_t, s: *It<T>)() =
    *s |-> ?v &*& slice_ptr_valid::<T>(v.ptr, v.n) == true &*& full_borrow(a, slice_elems_fbc::<T>(t, v.ptr, v.n));
@*/

unsafe fn as_mut_slice<'a, 'b, T: 'a>(s: *mut It<T>) -> &'b mut [T]
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true &*& full_borrow('b, it_fbc::<T>('a, t, s));
//@ ens thread_token(t) &*& [q]lifetime_token('b) &*& full_borrow('b, slice_elems_fbc::<T>(t, result as *T, result.len()));
{
    //@ open_full_borrow_strong_('b, it_fbc::<T>('a, t, s));
    //@ open it_fbc::<T>('a, t, s)();
    //@ assert *s |-> ?v;
    //@ let x = v.ptr;
    //@ let n = v.n;
    //@ close self_part::<T>(s, v)();
    //@ close full_borrow_('a, slice_elems_fbc::<T>(t, x, n))();
    //@ close sep(self_part::<T>(s, v), full_borrow_('a, slice_elems_fbc::<T>(t, x, n)))();
    /*@
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, sep(self_part::<T>(s, v), full_borrow_('a, slice_elems_fbc::<T>(t, x, n))), it_fbc::<T>('a, t, s))() {
            open Ctx();
            open sep(self_part::<T>(s, v), full_borrow_('a, slice_elems_fbc::<T>(t, x, n)))();
            open self_part::<T>(s, v)();
            open full_borrow_('a, slice_elems_fbc::<T>(t, x, n))();
            close it_fbc::<T>('a, t, s)();
        } {
            close_full_borrow_strong_();
        }
    }
    @*/
    //@ full_borrow_split('b, self_part::<T>(s, v), full_borrow_('a, slice_elems_fbc::<T>(t, x, n)));
    //@ full_borrow_unnest('b, 'a, slice_elems_fbc::<T>(t, x, n));
    //@ lifetime_inclusion_glb('b, 'b, 'a);
    //@ full_borrow_mono(lifetime_intersection('b, 'a), 'b, slice_elems_fbc::<T>(t, x, n));
    //@ open_full_borrow(q/2, 'b, self_part::<T>(s, v));
    //@ open self_part::<T>(s, v)();
    //@ lend_slice_begin::<'b, T>(t, x, n);
    let r = from_raw_parts_mut((*s).ptr, (*s).n);
    //@ lend_slice_end::<'b, T>(t, x, r as *T, n);
    //@ close self_part::<T>(s, v)();
    //@ close_full_borrow(self_part::<T>(s, v));
    //@ leak full_borrow('b, self_part::<T>(s, v));
    r
}

unsafe fn ok_as_mut_slice_again(i: *mut It<u8>)
//@ req thread_token(?t) &*& *i |-> ?v &*& slice_ptr_valid::<u8>(v.ptr, v.n) == true &*& full_borrow('static, slice_elems_fbc::<u8>(t, v.ptr, v.n));
//@ ens thread_token(t) &*& *i |-> ?w &*& slice_ptr_valid::<u8>(w.ptr, w.n) == true &*& full_borrow('static, slice_elems_fbc::<u8>(t, w.ptr, w.n));
{
    //@ close it_fbc::<u8>('static, t, i)();
    //@ let k1 = begin_lifetime();
    {
        //@ let_lft 'k1 = k1;
        //@ borrow('k1, it_fbc::<u8>('static, t, i));
        //@ lifetime_inclusion_static('k1);
        let a = as_mut_slice/*@::<'static, 'k1, u8>@*/(i);
        //@ leak full_borrow('k1, _);
    }
    //@ end_lifetime(k1);
    //@ borrow_end(k1, it_fbc::<u8>('static, t, i));
    //@ let k2 = begin_lifetime();
    {
        //@ let_lft 'k2 = k2;
        //@ borrow('k2, it_fbc::<u8>('static, t, i));
        //@ lifetime_inclusion_static('k2);
        let b = as_mut_slice/*@::<'static, 'k2, u8>@*/(i);
        //@ leak full_borrow('k2, _);
    }
    //@ end_lifetime(k2);
    //@ borrow_end(k2, it_fbc::<u8>('static, t, i));
    //@ open it_fbc::<u8>('static, t, i)();
}

unsafe fn ok_as_mut_slice_once<'b>(i: *mut It<u8>)
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& full_borrow('b, it_fbc::<u8>('static, t, i));
//@ ens true;
{
    //@ lifetime_inclusion_static('b);
    let a = as_mut_slice/*@::<'static, 'b, u8>@*/(i);
    std::process::abort();
}

unsafe fn bad_as_mut_slice_twice<'b>(i: *mut It<u8>)
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& full_borrow('b, it_fbc::<u8>('static, t, i));
//@ ens true;
{
    //@ lifetime_inclusion_static('b);
    let a = as_mut_slice/*@::<'static, 'b, u8>@*/(i);
    let b = as_mut_slice/*@::<'static, 'b, u8>@*/(i); //~should_fail
    std::process::abort();
}

// ---- Known gaps. These are undefined behavior, and VeriFast accepts them: a `&mut [T]` that is borrowed again or moved needs no permission.

unsafe fn gap_borrowed_after_end(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens x[..2] |-> ?ws;
{
    let a = from_raw_parts_mut(x, 2);
    //@ end_slice_mut::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(x, 2, _);
    *x = 9;
    //@ close array::<u8>(x, 2, _);
    let s: &mut [u8] = &mut *a;
}

unsafe fn gap_moved_after_end(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens x[..2] |-> ?ws;
{
    let a = from_raw_parts_mut(x, 2);
    //@ end_slice_mut::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(x, 2, _);
    *x = 9;
    //@ close array::<u8>(x, 2, _);
    let s = a;
}

// The first element has ended, the second one is written through the slice as a whole.
unsafe fn gap_borrowed_after_one_ended(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens x[..2] |-> ?ws;
{
    let a = from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<u8>(a as *u8, x, 2);
    //@ open array::<u8>(a as *u8, 2, _);
    //@ end_ref_mut::<u8>(a as *u8);
    *x = 9;
    let s: &mut [u8] = &mut *a;
    //@ open array::<u8>(a as *u8 + 1, 1, _);
    s[1] = 1;
    //@ close array::<u8>(a as *u8 + 1, 1, _);
    //@ end_slice_mut::<u8>(a as *u8 + 1, x + 1, 1);
    //@ close array::<u8>(x, 2, _);
}

fn main() {}
