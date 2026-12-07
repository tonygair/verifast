// SOUNDNESS (G281). A struct with repr(align(N)) and one field. The alignment and the memory of the field are not enough for a reference to the struct.
// rustc relies on the alignment of a reference.
use std::cell::UnsafeCell;

#[repr(align(64))]
pub struct A { x: u8 }
//@ pred <A>.own(t, s) = true;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;
#[repr(align(64))]
pub struct Outer { s: S }
//@ pred <Outer>.own(t, s) = true;

#[repr(align(64))]
pub struct C { c: UnsafeCell<u16> }
//@ pred <C>.own(t, s) = true;

unsafe fn plain_field(p: *const A)
//@ req (*p).x |-> ?v;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv::<A>();
    //@ open_ref_init_perm_A(r);
    //@ init_ref_readonly(&(*r).x, 1/2);
    //@ close_ref_initialized_A(r); //~should_fail
    let _r: &A = &*p;
    //@ assume(false);
}

unsafe fn padding_of_plain_field(p: *const A)
//@ req (*p).x |-> ?v;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ open_ref_init_perm_A(r);
    //@ init_ref_padding_A(r, 1/2); //~should_fail
    //@ assume(false);
}

unsafe fn field_with_cell(p: *const Outer)
//@ req is_valid_ref_address::<S>(&(*p).s) == true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv::<Outer>();
    //@ open_ref_init_perm_Outer(r);
    //@ assume(is_valid_ref_address::<S>(&(*r).s));
    //@ close_ref_initialized_S(&(*r).s, 1);
    //@ close_ref_initialized_Outer(r); //~should_fail
    let _r: &Outer = &*p;
    //@ assume(false);
}

unsafe fn cell(p: *const C)
//@ req p as usize != 0 &*& p as usize % 2 == 0 &*& pointer_within_limits(p) == true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv::<C>();
    //@ close_ref_initialized_C(r, 1); //~should_fail
    let _r: &C = &*p;
    //@ assume(false);
}

fn main() {}
