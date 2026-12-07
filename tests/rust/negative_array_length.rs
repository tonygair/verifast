// An array has no negative length (G305). Ghost code can mention `[(); N]` for an N that is negative, because a const argument of type i32 can be.

#[repr(C)]
struct S<const N: usize> { a: [(); N] }
//@ pred<N> <S<N>>.own(t, s) = true;

/*@

lem align_bound<T>()
    req true;
    ens 1 <= std::mem::align_of::<T>() &*& std::mem::align_of::<T>() <= usize::MAX;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<T>());
    std::num::NonZero_usize_limits(std::mem::Alignment::new(std::mem::align_of::<T>()).as_nonzero_usize());
}

// For any N: a chunk for an S<N>, from nothing.
lem make_S<N: ?Sized>() -> *S<N>
    req true;
    ens *result |-?-> _;
{
    align_bound::<S<N>>();
    align_bound::<[(); N]>();
    c_struct_layout::<S<N>>();
    let A = std::mem::align_of::<S<N>>();
    align_up_unique(0, A, 0);
    assert std::mem::size_of::<S<N>>() == 0;
    div_rem_nonneg_unique(A, A, 1, 0);
    let p = A as *S<N>;
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<S<N>>(p);
    return p;
}

lem open_negative<N: ?Sized>()
    req int_of_const(typeid(N)) < 0;
    ens true;
{
    let p = make_S::<N>();
    open_points_to_(p); //~should_fail
}

lem open_init_negative<N: ?Sized>(p: *S<N>)
    req *p |-> ?s &*& int_of_const(typeid(N)) < 0;
    ens true;
{
    open_points_to(p); //~should_fail
}

lem close_struct_negative<N: ?Sized>()
    req int_of_const(typeid(N)) < 0;
    ens true;
{
    let p = make_S::<N>();
    to_u8s_(p);
    close_struct(p); //~should_fail
}

lem array__negative<N: ?Sized>(p: *[(); N])
    req *p |-?-> _ &*& int_of_const(typeid(N)) < 0;
    ens true;
{
    Array__to_array_(p); //~should_fail
}

lem array_negative<N: ?Sized>(p: *[(); N])
    req *p |-> _ &*& int_of_const(typeid(N)) < 0;
    ens true;
{
    Array_to_array(p); //~should_fail
}

lem open_not_negative<N: ?Sized>()
    req 0 <= int_of_const(typeid(N));
    ens true;
{
    let p = make_S::<N>();
    open_points_to_(p);
    leak array_::<()>(_, _, _);
}

lem close_struct_not_negative<N: ?Sized>()
    req 0 <= int_of_const(typeid(N));
    ens true;
{
    let p = make_S::<N>();
    to_u8s_(p);
    close_struct(p);
    leak array_::<()>(_, _, _);
}

@*/

// A negative const argument is fine as such.
unsafe fn negative_arg<const N: i32>()
//@ req int_of_const(typeid(N)) < 0;
//@ ens true;
//@ on_unwind_ens false;
{}

unsafe fn literal_length(p: *const S<3>)
//@ req *p |-> ?s;
//@ ens *p |-> s;
{
    negative_arg::<-5>();
    //@ open_points_to(p);
    //@ close_points_to(p);
}

fn main() {}
