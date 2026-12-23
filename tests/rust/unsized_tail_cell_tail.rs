// Attack A3c (2026-12-23), now refused (the exporter looks into the slice tail, so this is create_ref_cell_struct_raw): a slice tail of cells, `struct C { inner: [MyCell] }`. For a sized struct with an UnsafeCell, `&*x` through a raw
// pointer is create_ref_cell_struct_raw, which asks for the memory (G258), because close_ref_initialized_MyCell asks only for a valid
// address. If `&*x` for C is plain create_ref, a reference to memory that is not there (e.g. freed) verifies.

use std::cell::UnsafeCell;

pub struct MyCell {
    v: UnsafeCell<u8>,
}

#[repr(transparent)]
pub struct C {
    inner: [MyCell],
}

/*@
pred <MyCell>.own(t, v) = true;
pred <C>.own(t, v) = true;
@*/

// CONTROL: the sized case. `&*x` for one MyCell through a raw pointer, no memory: must fail (create_ref_cell_struct_raw).
unsafe fn dangling_ref_sized<'a>(x: *const MyCell) -> &'a MyCell
//@ req is_valid_ref_address::<MyCell>(x) == true &*& pointer_within_limits(x) == true;
//@ ens true;
{
    //@ let p = precreate_ref(x);
    //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
    //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
    //@ open_ref_init_perm_MyCell(p);
    //@ close_ref_initialized_MyCell(p, 1);
    unsafe { &*x } //~should_fail
}

// The same through the slice tail. No memory is asked for: x may point into a freed allocation (its provenance limits still hold).
unsafe fn dangling_ref<'a>(x: *const [MyCell]) -> &'a C
//@ req x.len() == 1 &*& is_valid_ref_address::<MyCell>(x as *MyCell) == true &*& pointer_within_limits(x as *MyCell) == true &*& slice_ptr_valid::<MyCell>(x as *MyCell, 1) == true;
//@ ens ref_initialized(result);
{
    //@ let xs = x as *C;
    //@ let p = precreate_ref(xs);
    //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((xs as pointer).provenance));
    //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((xs as pointer).provenance));
    //@ open_ref_init_perm_C(p);
    //@ open_ref_init_perm_slice(&(*p).inner);
    //@ let q = &(*p).inner as *MyCell;
    //@ open slice_ref_init_perm::<MyCell>(q, _, 1);
    //@ open_ref_init_perm_MyCell(q);
    //@ close_ref_initialized_MyCell(q, 1);
    //@ open slice_ref_init_perm::<MyCell>(q + 1, _, 0);
    //@ close slice_ref_initialized::<MyCell>(q + 1, 0);
    //@ close slice_ref_initialized::<MyCell>(q, 1);
    //@ close_ref_initialized_slice(&(*p).inner);
    //@ close_ref_initialized_C(p, 1);
    unsafe { &*(x as *const C) } //~should_fail
}

fn main() {}
