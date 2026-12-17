// SOUNDNESS (G225, G240): a struct in memory is aligned. close_struct did not check that. And the chunks for the fields of a struct
// do not always imply it: not for a field that is an empty array, nor for a struct with repr(align).

#![allow(dead_code)]

struct Q { x: u64 }

#[derive(Clone, Copy)]
struct Z { a: [u64; 0], b: u8 }

#[derive(Clone, Copy)]
struct One { a: [u64; 0] }

#[repr(align(16))]
#[derive(Clone, Copy)]
struct Aligned { b: u8 }

// The precondition is satisfiable.
unsafe fn close_struct_false(p: *mut u8)
//@ req p[..std::mem::size_of::<Q>()] |-?-> _ &*& pointer_within_limits(&(*(p as *Q)).x) == true &*& &(*(p as *Q)).x as usize % std::mem::align_of::<u64>() != 0;
//@ ens false;
{
    //@ close_struct(p as *Q); //~should_fail
    (*(p as *mut Q)).x = 1;
    //@ open Q_x(p as *Q, _);
    //@ to_u8s_::<u64>(&(*(p as *Q)).x);
}

unsafe fn close_struct_aligned(p: *mut u8)
//@ req p[..std::mem::size_of::<Q>()] |-?-> _ &*& p as usize % std::mem::align_of::<Q>() == 0;
//@ ens p[..std::mem::size_of::<Q>()] |-?-> _;
{
    //@ close_struct(p as *Q);
    (*(p as *mut Q)).x = 1;
    //@ open_struct(p as *Q);
}

unsafe fn close_points_to_empty(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u64>(p as *u64, 0, nil);
    //@ close_points_to(p as *[u64; 0]); //~should_fail
}

unsafe fn read_struct(p: *mut One)
//@ req pointer_within_limits(&(*p).a as *u64) == true;
//@ ens true;
{
    //@ close array::<u64>(&(*p).a as *u64, 0, nil);
    let _z = *p; //~should_fail
}

unsafe fn write_struct(p: *mut One, z: One)
//@ req pointer_within_limits(&(*p).a as *u64) == true;
//@ ens true;
{
    //@ close array_::<u64>(&(*p).a as *u64, 0, nil);
    *p = z; //~should_fail
}

// One byte is not enough, at any address.
unsafe fn read_repr_align(p: *mut Aligned) -> Aligned
//@ req (*p).b |-> ?b;
//@ ens (*p).b |-> b;
{
    *p //~should_fail
}

unsafe fn read_repr_align_no_padding(p: *mut Aligned) -> Aligned
//@ req (*p).b |-> ?b &*& p as usize % std::mem::align_of::<Aligned>() == 0;
//@ ens (*p).b |-> b;
{
    *p //~should_fail
}

unsafe fn read_repr_align_ok(p: *mut Aligned) -> Aligned
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    *p
}

unsafe fn locals(p: *mut Z)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ open_points_to(p);
    let z = *p;
    //@ close_points_to(p);
    let _z1 = z;
    let o = Aligned { b: 1 };
    let _o1 = o;
}

// The alignment of a u8 is 1.
unsafe fn bytes(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{
    //@ points_to_limits(p);
    //@ close array::<u8>(p, 0, nil);
    let _a = *(p as *mut [u8; 0]);
}

fn main() {}
