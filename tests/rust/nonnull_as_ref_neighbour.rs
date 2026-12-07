// SOUNDNESS (G270). NonNull::as_ref makes a new reference; see nonnull_as_ref.rs. This case has its own file, because VeriFast stops at it: as_ref is not
// supported for UnsafeCells (G258, see nonnull_as_ref_cells.rs).
use std::cell::UnsafeCell;
use std::ptr::NonNull;

// A `&UnsafeCell<u8>` to the byte after the one that `r` refers to.
unsafe fn neighbour<'a>(r: &'a u8)
//@ req pointer_within_limits(r as *u8 + 1) == true &*& r as *u8 as usize + 1 != 0 &*& *(ref_origin(r as *u8) + 1) |-> 7;
//@ ens *(ref_origin(r as *u8) + 1) |-> 8;
//@ on_unwind_ens false;
{
    let q = (r as *const u8).add(1) as *mut UnsafeCell<u8>;
    let mut n: NonNull<UnsafeCell<u8>> = NonNull::new_unchecked(q);
    //@ let n0 = precreate_ref(&n);
    //@ std::ptr::init_ref_NonNull(n0, 1/2);
    let s: &'a UnsafeCell<u8> = NonNull::as_ref(&n); //~should_fail
    //@ std::ptr::end_ref_NonNull(n0);
    UnsafeCell::get(s).write(8);
    n = NonNull::new_unchecked(q);
}

fn main() {}
