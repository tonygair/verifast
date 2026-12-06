// Empty arrays and values without bytes that the checks for G253 must not refuse.

#![allow(dead_code)]

struct Unit;

struct Pair { u: Unit, x: u8 }

/*@

lem aligned(p: *u16, n: usize)
    req p[..n] |-> _ &*& 0 < n;
    ens (p as *u8)[..n * std::mem::size_of::<u16>()] |-> _ &*& p as usize % std::mem::align_of::<u16>() == 0;
{
    array__to_u8s_(p, n);
}

lem there_and_back(p: *u16, n: usize)
    req p[..n] |-> _ &*& p as usize % std::mem::align_of::<u16>() == 0;
    ens p[..n] |-> _;
{
    array__to_u8s_(p, n);
    u8s__to_array_(p, n);
}

lem there_and_back_generic<T>(p: *T)
    req *p |-> _;
    ens *p |-> _;
{
    points_to__limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem unit(p: *Unit)
    req p as usize != 0 &*& pointer_within_limits(p) == true;
    ens *p |-> Unit {};
{
    close_points_to(p);
}

@*/

fn locals() {
    let mut u = Unit;
    let p = &raw mut u;
    unsafe { *p = Unit; }
    let mut x = ();
    let q = &raw mut x;
    unsafe { *q = (); }
}

unsafe fn dangling()
//@ req true;
//@ ens true;
{
    *(1 as *mut ()) = ();
}

unsafe fn field(p: *mut Pair)
//@ req *p |-> _;
//@ ens *p |-> ?v &*& v.x == 1;
{
    //@ open_points_to_(p);
    (*p).u = Unit;
    (*p).x = 1;
    //@ close_points_to(p);
}

unsafe fn copy_nothing(p: *mut u8, q: *mut u8)
//@ req pointer_within_limits(p) == true &*& pointer_within_limits(q) == true;
//@ ens true;
{
    //@ close array::<u8>(p, 0, nil);
    //@ close array_::<u8>(q, 0, nil);
    std::ptr::copy_nonoverlapping(p, q, 0);
    //@ open array::<u8>(p, _, _);
    //@ open array::<u8>(q, _, _);
}

fn main() {}
