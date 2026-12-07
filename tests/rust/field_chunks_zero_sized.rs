// SOUNDNESS (G374): VeriFast assumed that two chunks for a field have different addresses if one of them is full, and that the fractions of the chunks at one
// address add up to at most 1. Neither holds if the field has size 0: several such places can have the same address.
#![allow(dead_code)]

pub enum One { Only }
pub struct A { v: [u8; 0] }
pub struct O { v: One }
pub struct G<X> { v: X }
pub struct H<X> { v: X, w: X }
pub struct S { v: i32 }

/*@
// Without bytes, a chunk can be made from nothing, as often as one likes.
lem make<X>(p: *G<X>)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<X>>() == 0 &*& std::mem::size_of::<G<X>>() == 0;
    ens (*p).v |-> _;
{
    close array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<G<X>>(p);
    open_points_to_(p);
}
@*/

unsafe fn made_twice<X>(p: *const G<X>)
//@ req p as usize != 0 &*& pointer_within_limits(p) == true &*& p as usize % std::mem::align_of::<G<X>>() == 0 &*& std::mem::size_of::<G<X>>() == 0;
//@ ens false;
{
    //@ make(p);
    //@ make(p);
    //@ assert false; //~should_fail
}

unsafe fn empty_array(p: *mut A, q: *mut A)
//@ req (*p).v |-> ?a &*& (*q).v |-> ?b &*& p as usize == q as usize;
//@ ens false;
{
    //@ assert false; //~should_fail
}

unsafe fn one_variant(p: *mut O, q: *mut O)
//@ req (*p).v |-> ?a &*& (*q).v |-> ?b &*& p as usize == q as usize;
//@ ens false;
{
    //@ assert false; //~should_fail
}

unsafe fn generic<X>(p: *mut G<X>, q: *mut G<X>)
//@ req (*p).v |-> ?a &*& (*q).v |-> ?b &*& p as usize == q as usize;
//@ ens false;
{
    //@ assert false; //~should_fail
}

unsafe fn opened<X>(p: *mut H<X>, q: *mut H<X>)
//@ req *p |-> ?a &*& *q |-> ?b &*& p as usize == q as usize;
//@ ens false;
{
    //@ open_points_to(p);
    //@ open_points_to(q);
    //@ assert false; //~should_fail
}

unsafe fn sum<X>(p: *mut G<X>)
//@ req [2/3](*p).v |-> ?a &*& [2/3](*p).v |-> ?b;
//@ ens false;
{
    //@ assert false; //~should_fail
}

unsafe fn sum_merge_fractions<X>(p: *mut G<X>, q: *mut G<X>)
//@ req [2/3](*p).v |-> ?a &*& [2/3](*q).v |-> ?b &*& p == q;
//@ ens false;
{
    //@ merge_fractions (*p).v |-> _;
    //@ assert false; //~should_fail
}

// These are still known.

unsafe fn int_ok(p: *mut S, q: *mut S)
//@ req (*p).v |-> ?a &*& (*q).v |-> ?b;
//@ ens (*p).v |-> a &*& (*q).v |-> b &*& p as usize != q as usize;
{
}

unsafe fn size_known_ok<X>(p: *mut G<X>, q: *mut G<X>)
//@ req (*p).v |-> ?a &*& (*q).v |-> ?b &*& std::mem::size_of::<X>() != 0;
//@ ens (*p).v |-> a &*& (*q).v |-> b &*& p as usize != q as usize;
{
}

unsafe fn sum_ok(p: *mut S)
//@ req [?f](*p).v |-> ?a &*& [?g](*p).v |-> ?b;
//@ ens [f + g](*p).v |-> a &*& a == b &*& f + g <= 1;
{
}

unsafe fn halves_ok<X>(p: *mut G<X>)
//@ req [1/2](*p).v |-> ?a &*& [1/2](*p).v |-> ?b;
//@ ens (*p).v |-> a &*& a == b;
{
}

fn main() {}
