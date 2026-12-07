// SOUNDNESS (G279, G304). In ghost code, a usize can be negative and an address can be greater than usize::MAX. Trusted lemmas must not say anything false about them.
#![allow(dead_code)]
pub struct Unit;
/*@
lem negative_size(p: *Unit)
    req *p |-> _ &*& std::mem::size_of::<Unit>() == 0;
    ens false;
{
    to_u8s_(p);
    u8s__to_array_::<Unit>(p, -1); //~should_fail
}

lem negative_size_at_lft<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& p as usize != 0 &*& pointer_within_limits(p as *u8) == true &*& p as usize % std::mem::align_of::<T>() == 0;
    ens false;
{
    close array_at_lft_::<u8>('static, p as *u8, 0, nil);
    u8s_at_lft__to_array_at_lft_::<T>(p, -1); //~should_fail
}

lem address_too_large(q: *u8)
    req q as usize == usize::MAX &*& pointer_within_limits(q) == true;
    ens ptr_wrapping_add(q, 1) as usize == usize::MAX + 1;
{
    let p = q + 1;
    ptr_wrapping_sub_in_limits(p, 1); //~should_fail
    ptr_wrapping_add_sub_address(p, 1);
}

// G304.
lem outside_limits(q: *u8, n: usize)
    req pointer_within_limits(q) == true &*& q as usize != 0 &*& 0 <= n &*& q as usize + n <= usize::MAX;
    ens ptr_wrapping_add(q, n) == q + n;
{
    let p = q + n;
    ptr_wrapping_sub_in_limits(p, n); //~should_fail
    ptr_wrapping_add_sub(p, n);
}

// What stays possible.
lem size_zero(p: *Unit)
    req *p |-> _ &*& std::mem::size_of::<Unit>() == 0;
    ens p[..3] |-> _;
{
    points_to__limits(p);
    to_u8s_(p);
    u8s__to_array_::<Unit>(p, 3);
}

lem sub_within_limits(p: *u8)
    req pointer_within_limits(p) == true &*& pointer_within_limits(p - 1) == true;
    ens ptr_wrapping_sub(p, 1) == p - 1;
{
    ptr_wrapping_sub_in_limits(p, 1);
}
@*/
fn main() {}
