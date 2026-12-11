// verifast_options{ignore_unwind_paths}

// is_empty, split_at_mut_unchecked and split_at_mut of `*mut [T]`. Each bad_ fn is refused; the ok_ fn before it differs only in what makes it right.

#![feature(raw_slice_split)]

unsafe fn ok_is_empty<T>(s: *mut [T]) -> bool
//@ req true;
//@ ens result == (s.len() == 0);
{
    s.is_empty()
}

unsafe fn bad_is_empty<T>(s: *mut [T]) -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    s.is_empty()
}

unsafe fn ok_unchecked_at_len<T>(s: *mut [T], mid: usize) -> (*mut [T], *mut [T])
//@ req mid == s.len() &*& mid * std::mem::size_of::<T>() <= isize::MAX &*& pointer_within_limits(s as *T + mid) == true;
//@ ens result.0 as *T == s as *T &*& result.0.len() == mid &*& result.1 as *T == s as *T + mid &*& result.1.len() == 0;
{
    s.split_at_mut_unchecked(mid)
}

unsafe fn bad_unchecked_past_the_end<T>(s: *mut [T], mid: usize) -> (*mut [T], *mut [T])
//@ req mid == s.len() + 1 &*& mid * std::mem::size_of::<T>() <= isize::MAX &*& pointer_within_limits(s as *T + mid) == true;
//@ ens true;
{
    s.split_at_mut_unchecked(mid) //~should_fail
}

// It panics, so nothing after the call runs.
unsafe fn ok_checked_past_the_end<T>(s: *mut [T], mid: usize)
//@ req mid == s.len() + 1 &*& mid * std::mem::size_of::<T>() <= isize::MAX &*& pointer_within_limits(s as *T + mid) == true;
//@ ens false;
{
    let _r = s.split_at_mut(mid);
}

unsafe fn bad_checked_at_len<T>(s: *mut [T], mid: usize)
//@ req mid == s.len() &*& mid * std::mem::size_of::<T>() <= isize::MAX &*& pointer_within_limits(s as *T + mid) == true;
//@ ens false; //~should_fail
{
    let _r = s.split_at_mut(mid);
}

unsafe fn ok_null_at_0()
//@ req true;
//@ ens true;
{
    let s = std::ptr::slice_from_raw_parts_mut(std::ptr::null_mut::<u8>(), 5);
    let _r = s.split_at_mut_unchecked(0);
}

unsafe fn bad_null_at_1()
//@ req true;
//@ ens true;
{
    let s = std::ptr::slice_from_raw_parts_mut(std::ptr::null_mut::<u8>(), 5);
    let _r = s.split_at_mut_unchecked(1); //~should_fail
}

unsafe fn bad_null_at_1_checked()
//@ req true;
//@ ens true;
{
    let s = std::ptr::slice_from_raw_parts_mut(std::ptr::null_mut::<u8>(), 5);
    let _r = s.split_at_mut(1); //~should_fail
}

// The halves are raw pointers: access doesn't come with them.
unsafe fn ok_write_first_half(s: *mut [u8])
//@ req s.len() == 2 &*& pointer_within_limits(s as *u8 + 1) == true &*& *(s as *u8) |-> _;
//@ ens *(s as *u8) |-> 7;
{
    let r = s.split_at_mut_unchecked(1);
    let p = r.0 as *mut u8;
    *p = 7;
}

unsafe fn bad_write_first_half(s: *mut [u8])
//@ req s.len() == 2 &*& pointer_within_limits(s as *u8 + 1) == true;
//@ ens true;
{
    let r = s.split_at_mut_unchecked(1);
    let p = r.0 as *mut u8;
    *p = 7; //~should_fail
}

fn main() {}
