// References to a struct whose only field is an UnsafeCell that the check for G258 must not refuse. See also safe_abstraction/cell.rs.
use std::cell::UnsafeCell;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem valid_ref_address_of_ref<T>(r: *T, p: *T)
    req is_valid_ref_address(p) == true &*& ref_origin(r) == ref_origin(p);
    ens is_valid_ref_address(r) == true;
{
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
}
@*/

unsafe fn with_memory(p: *const S)
//@ req *p |-> ?s;
//@ ens *p |-> s;
{
    //@ points_to_valid_ref_address(p);
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ valid_ref_address_of_ref(r, p);
    //@ close_ref_initialized_S(r, 1);
    let _r: &S = &*p;
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

// Nothing changes for a struct without an UnsafeCell.
pub struct P { x: u16 }
//@ pred <P>.own(t, s) = true;

unsafe fn no_unsafe_cell(p: *const P) -> u16
//@ req (*p).x |-> ?x;
//@ ens (*p).x |-> x;
{
    //@ let r = precreate_ref(p);
    //@ open_ref_init_perm_P(r);
    //@ open P_x(p, x);
    //@ init_ref_readonly(&(*r).x, 1/2);
    //@ close_ref_initialized_P(r, 1);
    let p_ref: &P = &*p;
    let result = p_ref.x;
    //@ open_ref_initialized_P(r);
    //@ end_ref_readonly(&(*r).x);
    result
}

fn main() {}
