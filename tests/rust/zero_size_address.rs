// SOUNDNESS (G253). An array chunk of length 0 can be made at any address within its limits, also if it is not aligned, and at address 0. For a
// value of a struct without fields, there are no chunks at all. These say nothing about the address, but some lemmas promised that it is
// aligned, and a points_to chunk, which says that it is aligned and not null, could be made from them. Each of these was accepted.

#![allow(dead_code)]

struct Unit;
struct Nested { u: Unit }

/*@

lem aligned_anywhere(p: *u16)
    req pointer_within_limits(p) == true;
    ens p as usize % std::mem::align_of::<u16>() == 0; //~should_fail
{
    close array_::<u16>(p, 0, nil);
    array__to_u8s_::<u16>(p, 0);
    leak array_::<u8>(_, _, _);
}

lem aligned_anywhere_at_lft(p: *u16)
    req pointer_within_limits(p) == true;
    ens p as usize % std::mem::align_of::<u16>() == 0; //~should_fail
{
    close array_at_lft_::<u16>('static, p, 0, nil);
    array_at_lft__to_u8s_at_lft_::<u16>(p, 0);
    leak array_at_lft_::<u8>(_, _, _, _);
}

lem struct_at_null()
    req true;
    ens false;
{
    let p = 0 as *Unit;
    close_points_to(p); //~should_fail
    points_to_limits(p);
}

lem nested_struct_at_null()
    req true;
    ens *(0 as *Nested) |-> _;
{
    close_points_to(0 as *Nested); //~should_fail
}

lem struct_anywhere(p: *Unit)
    req true;
    ens pointer_within_limits(p) == true;
{
    close_points_to(p); //~should_fail
    points_to_limits(p);
    leak *p |-> _;
}

lem from_no_bytes_at_null<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& p as usize == 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens false;
{
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<T>(p); //~should_fail
    points_to__limits::<T>(p);
}

lem array_from_no_bytes_at_null<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& p as usize == 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens false;
{
    close array_::<u8>(p as *u8, 0, nil);
    u8s__to_array_::<T>(p, 1); //~should_fail
    open array_::<T>(p, 1, _);
    points_to__limits::<T>(p);
}

lem from_no_bytes_at_null_at_lft<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& p as usize == 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens points_to_at_lft_('static, p, _);
{
    close array_at_lft_::<u8>('static, p as *u8, 0, nil);
    from_u8s__at_lft::<T>(p); //~should_fail
}

lem array_from_no_bytes_at_null_at_lft<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& p as usize == 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens array_at_lft_('static, p, 1, _);
{
    close array_at_lft_::<u8>('static, p as *u8, 0, nil);
    u8s_at_lft__to_array_at_lft_::<T>(p, 1); //~should_fail
}

lem empty_array_at_null<T>(p: *T)
    req p as usize == 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens *(p as *[T; 0]) |-> _;
{
    close array::<T>(p, 0, nil);
    array_to_Array::<T, 0>(p as *[T; 0]); //~should_fail
}

@*/

unsafe fn empty_array_read(p: *mut [u8; 0])
//@ req p as usize == 0 &*& pointer_within_limits(p as *u8) == true;
//@ ens true;
{
    //@ close array::<u8>(p as *u8, 0, nil);
    let _a = *p; //~should_fail
    //@ leak array::<u8>(p as *u8, _, _);
}

unsafe fn struct_write(p: *mut Unit)
//@ req true;
//@ ens true;
{
    *p = Unit; //~should_fail
}

unsafe fn copy_nothing(p: *mut u16, q: *mut u16)
//@ req pointer_within_limits(p) == true &*& pointer_within_limits(q) == true;
//@ ens true;
{
    //@ close array::<u16>(p, 0, nil);
    //@ close array_::<u16>(q, 0, nil);
    std::ptr::copy_nonoverlapping(p, q, 0); //~should_fail
    //@ leak array::<u16>(p, _, _) &*& array::<u16>(q, _, _);
}

fn main() {}
