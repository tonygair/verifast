// As align_struct_ref.rs, with the memory of the whole struct.
#[repr(align(64))]
pub struct A { x: u8 }
//@ pred <A>.own(t, s) = true;

unsafe fn read(p: *const A) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v.x;
{
    //@ let r = precreate_ref(p);
    //@ open_points_to(p);
    //@ open_ref_init_perm_A(r);
    //@ init_ref_readonly(&(*r).x, 1/2);
    //@ init_ref_padding_A(r, 1/2);
    //@ close_ref_initialized_A(r);
    let a: &A = &*p;
    let result = a.x;
    //@ open_ref_initialized_A(r);
    //@ end_ref_readonly(&(*r).x);
    //@ end_ref_padding_A(r);
    //@ close_points_to(p);
    result
}

fn main() {}
