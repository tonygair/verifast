// verifast_options{ignore_unwind_paths}

// `[T]::get_unchecked_mut` with an index of any type, also a type parameter, and `[T; N]::as_mut_slice` (G97).

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::slice::SliceIndex;

unsafe fn area_mut<T, I, Output: ?Sized>(a: &mut [T; 8], index: I) -> &mut Output
where
    I: SliceIndex<[T], Output = Output>,
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true &*& std::slice::slice_index_in_bounds::<I>(index, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs &*& result as pointer == std::slice::slice_index_ptr::<T, I>(a as *T, index);
{
    a.as_mut_slice().get_unchecked_mut(index)
}

unsafe fn area_mut_unchecked<T, I, Output: ?Sized>(a: &mut [T; 8], index: I) -> &mut Output
where
    I: SliceIndex<[T], Output = Output>,
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs;
{
    a.as_mut_slice().get_unchecked_mut(index) //~should_fail
}

unsafe fn elem<T>(a: &mut [T; 8]) -> *mut T
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs &*& result == a as *T + 7;
{
    area_mut(a, 7) as *mut T
}

unsafe fn elem_oob<T>(a: &mut [T; 8]) -> *mut T
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs;
{
    area_mut(a, 8) as *mut T //~should_fail
}

unsafe fn range<T>(a: &mut [T; 8]) -> *mut [T]
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs &*& result as *T == a as *T + 2 &*& result.len() == 6;
{
    area_mut(a, 2..8) as *mut [T]
}

unsafe fn range_oob<T>(a: &mut [T; 8]) -> *mut [T]
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs;
{
    area_mut(a, 2..9) as *mut [T] //~should_fail
}

unsafe fn range_reversed<T>(a: &mut [T; 8]) -> *mut [T]
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs;
{
    area_mut(a, 3..2) as *mut [T] //~should_fail
}

unsafe fn range_to<T>(a: &mut [T; 8]) -> *mut [T]
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs &*& result as *T == a as *T &*& result.len() == 8;
{
    area_mut(a, ..8) as *mut [T]
}

unsafe fn range_to_oob<T>(a: &mut [T; 8]) -> *mut [T]
//@ req [?f](a as *T)[..8] |-> ?vs &*& slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens [f](a as *T)[..8] |-> vs;
{
    area_mut(a, ..9) as *mut [T] //~should_fail
}

// The result gives no more access than the caller had.
unsafe fn write_read_only(a: &mut [u8; 8])
//@ req [1/2](a as *u8)[..8] |-> ?vs &*& slice_ptr_valid::<u8>(a as *u8, 8) == true;
//@ ens [1/2](a as *u8)[..8] |-> vs;
{
    let p: &mut u8 = area_mut(a, 0);
    //@ open [1/2]array(a as *u8, 8, vs);
    *p = 0u8; //~should_fail
}

// The array's memory could be gone.
unsafe fn no_elements<T>(a: &mut [T; 8])
//@ req slice_ptr_valid::<T>(a as *T, 8) == true;
//@ ens true;
{
    a.as_mut_slice(); //~should_fail
}

unsafe fn address_not_valid<T>(a: &mut [T; 0])
//@ req (a as *T)[..0] |-> ?vs;
//@ ens (a as *T)[..0] |-> vs;
{
    a.as_mut_slice(); //~should_fail
}

unsafe fn no_elements_index<T, I>(s: &mut [T], index: I)
where
    I: SliceIndex<[T]>,
//@ req slice_ptr_valid::<T>(s as *T, s.len()) == true &*& std::slice::slice_index_in_bounds::<I>(index, s.len()) == true;
//@ ens true;
{
    s.get_unchecked_mut(index); //~should_fail
}

unsafe fn after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u64>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let a = p as *mut [u8; 8];
    dealloc(p, layout);
    (&mut *a).as_mut_slice(); //~should_fail
}

unsafe fn part_mut<T, I, Output: ?Sized>(s: &mut [T], index: I) -> &mut Output
where
    I: SliceIndex<[T], Output = Output>,
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*& std::slice::slice_index_in_bounds::<I>(index, s.len()) == true;
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result as pointer == std::slice::slice_index_ptr::<T, I>(s as *T, index);
{
    s.get_unchecked_mut(index)
}

unsafe fn before_free_range(p: *mut u8)
//@ req p[..8] |-> ?vs &*& slice_ptr_valid::<u8>(p, 8) == true;
//@ ens p[..8] |-> vs;
{
    let s = std::ptr::slice_from_raw_parts_mut(p, 8);
    part_mut(&mut *s, 2..4);
}

// Through `part_mut`, because VeriFast does not accept a direct call with a range, for another reason: the type of the result.
unsafe fn after_free_range()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u64>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 8);
    dealloc(p, layout);
    part_mut(&mut *s, 2..4); //~should_fail
}

// `Output` is declared `?Sized`: a pointer to it is not known to be thin.
fn output_not_known_thin<T, I: SliceIndex<[T]>>(p: *mut I::Output)
//@ req true;
//@ ens true;
{
    //@ assert (p as pointer).metadata == pointer_metadata_none; //~should_fail
}

/*@

lem consistent(p: *u8, r: std::ops::Range<usize>, s: std::ops::RangeTo<usize>, i: usize)
    req std::slice::slice_index_in_bounds::<usize>(i, 8) == true &*&
        std::slice::slice_index_in_bounds::<std::ops::Range<usize>>(r, 8) == true &*&
        std::slice::slice_index_in_bounds::<std::ops::RangeTo<usize>>(s, 8) == true &*&
        std::slice::slice_index_ptr::<u8, usize>(p, i) != std::slice::slice_index_ptr::<u8, std::ops::Range<usize>>(p, r) &*&
        std::slice::slice_index_ptr::<u8, std::ops::Range<usize>>(p, r) != std::slice::slice_index_ptr::<u8, std::ops::RangeTo<usize>>(p, s);
    ens false; //~should_fail
{
}

@*/

fn main() {}
