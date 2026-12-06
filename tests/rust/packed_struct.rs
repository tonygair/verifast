// SOUNDNESS (G240): the fields of a packed struct need not be aligned, but VeriFast takes each field in memory to be aligned. So
// `f` was accepted, and so was a write of a u64 at an odd address.

#[repr(C, packed)]
struct P { //~should_fail
    a: u8,
    x: u64,
}

unsafe fn f(p: *mut P)
//@ req (*p).x |-> ?v &*& &(*p).x as usize % std::mem::align_of::<u64>() != 0;
//@ ens false;
{
    //@ open P_x(p, v);
    //@ to_u8s_::<u64>(&(*p).x);
}

fn main() {}
