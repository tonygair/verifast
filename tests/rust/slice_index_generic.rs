// verifast_options{ignore_unwind_paths}

// `[T]::get_unchecked_mut` with an index of any type, also a type parameter, and `[T; N]::as_mut_slice` (G97).

use std::slice::SliceIndex;

unsafe fn area_mut<T, I, Output: ?Sized>(a: &mut [T; 8], index: I) -> &mut Output
where
    I: SliceIndex<[T], Output = Output>,
//@ req std::slice::slice_index_in_bounds::<I>(index, 8) == true;
//@ ens result as pointer == std::slice::slice_index_ptr::<T, I>(a as *T, index);
{
    a.as_mut_slice().get_unchecked_mut(index)
}

unsafe fn area_mut_unchecked<T, I, Output: ?Sized>(a: &mut [T; 8], index: I) -> &mut Output
where
    I: SliceIndex<[T], Output = Output>,
//@ req true;
//@ ens true;
{
    a.as_mut_slice().get_unchecked_mut(index) //~should_fail
}

unsafe fn elem<T>(a: &mut [T; 8]) -> *mut T
//@ req true;
//@ ens result == a as *T + 7;
{
    area_mut(a, 7) as *mut T
}

unsafe fn elem_oob<T>(a: &mut [T; 8]) -> *mut T
//@ req true;
//@ ens true;
{
    area_mut(a, 8) as *mut T //~should_fail
}

unsafe fn range<T>(a: &mut [T; 8]) -> *mut [T]
//@ req true;
//@ ens result as *T == a as *T + 2 &*& result.len() == 6;
{
    area_mut(a, 2..8) as *mut [T]
}

unsafe fn range_oob<T>(a: &mut [T; 8]) -> *mut [T]
//@ req true;
//@ ens true;
{
    area_mut(a, 2..9) as *mut [T] //~should_fail
}

unsafe fn range_reversed<T>(a: &mut [T; 8]) -> *mut [T]
//@ req true;
//@ ens true;
{
    area_mut(a, 3..2) as *mut [T] //~should_fail
}

unsafe fn range_to<T>(a: &mut [T; 8]) -> *mut [T]
//@ req true;
//@ ens result as *T == a as *T &*& result.len() == 8;
{
    area_mut(a, ..8) as *mut [T]
}

unsafe fn range_to_oob<T>(a: &mut [T; 8]) -> *mut [T]
//@ req true;
//@ ens true;
{
    area_mut(a, ..9) as *mut [T] //~should_fail
}

// The result gives no access.
unsafe fn write_no_perm(a: &mut [u8; 8])
//@ req true;
//@ ens true;
{
    *area_mut(a, 1) = 0u8; //~should_fail
}

/*@

// `Output` is declared `?Sized`: a pointer to it is not known to be thin.
lem output_not_known_thin<I, T>(p: *<I as std::slice::SliceIndex<[T]>>::Output)
    req true;
    ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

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
