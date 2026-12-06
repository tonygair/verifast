// `cast` on `*const T`, and `byte_sub` on `*const T` and `*mut T`, also for unsized pointees.

// Positive: `cast` is an `as` cast. Casting a fat pointer to a thin one drops the metadata.
fn cast_thin(p: *const u32) -> *const u8
//@ req true;
//@ ens result == p as *u8;
{
    p.cast::<u8>()
}

unsafe fn cast_fat(p: *const [u32]) -> *const u8
//@ req true;
//@ ens result == p as *u8 &*& (result as pointer).metadata == pointer_metadata_none;
{
    p.cast::<u8>()
}

// Positive: only the address changes; the provenance and the metadata (here, the length of the slice) stay.
unsafe fn sub_slice(p: *const [u32], n: usize) -> *const [u32]
/*@
req n <= isize::MAX &*& ptr_within_limits(p as pointer) == true &*& ptr_within_limits(ptr_add(p as pointer, -n)) == true;
@*/
/*@
ens result as usize == p as usize - n &*&
    (result as pointer).provenance == (p as pointer).provenance &*&
    (result as pointer).metadata == (p as pointer).metadata;
@*/
{
    p.byte_sub(n)
}

// Positive: `count` is in bytes, not in units of T.
unsafe fn sub_mut(p: *mut u32) -> *mut u32
//@ req ptr_within_limits(p as pointer) == true &*& ptr_within_limits(ptr_add(p as pointer, -4)) == true;
//@ ens result as usize == p as usize - 4;
{
    p.byte_sub(4)
}

unsafe fn sub_not_in_units_of_t(p: *mut u32) -> *mut u32
//@ req ptr_within_limits(p as pointer) == true &*& ptr_within_limits(ptr_add(p as pointer, -4)) == true;
//@ ens result as usize == p as usize - 16; //~should_fail
{
    p.byte_sub(4)
}

// The metadata is kept, not dropped.
unsafe fn sub_keeps_metadata(p: *const [u32]) -> *const [u32]
//@ req ptr_within_limits(p as pointer) == true &*& ptr_within_limits(ptr_add(p as pointer, -4)) == true;
//@ ens (result as pointer).metadata == pointer_metadata_none; //~should_fail
{
    p.byte_sub(4)
}

// The result must be in bounds of the allocation.
unsafe fn sub_result_out_of_bounds(p: *const [u32], n: usize) -> *const [u32]
//@ req n <= isize::MAX &*& ptr_within_limits(p as pointer) == true;
//@ ens true;
{
    p.byte_sub(n) //~should_fail
}

// So must the pointer itself. One made by `wrapping_add` can be out of bounds. (VeriFast assumes that a function's pointer parameters
// are within limits, so this needs a local variable.)
unsafe fn sub_from_wrapped(p: *const u8) -> *const u8
//@ req true;
//@ ens true;
{
    let q = p.wrapping_add(1000);
    q.byte_sub(1) //~should_fail
}

// The offset must fit in isize.
unsafe fn sub_offset_too_big(p: *const [u32], n: usize) -> *const [u32]
//@ req ptr_within_limits(p as pointer) == true &*& ptr_within_limits(ptr_add(p as pointer, -n)) == true;
//@ ens true;
{
    p.byte_sub(n) //~should_fail
}

fn main() {}
