// SOUNDNESS (G290). A PhantomData takes no memory, but a reference to one is never null. `Option` uses that.
#![allow(dead_code)]
use std::marker::PhantomData;

/*@
// A reference to x has the address of x, and the same limits.
lem same_address<T>(r: *T, x: *T)
    req ref_origin(r) == ref_origin(x) &*& is_valid_ref_address(x) == true;
    ens is_valid_ref_address(r) == true;
{
    assert (ref_origin(r) as pointer).address == (r as pointer).address;
    assert (ref_origin(x) as pointer).address == (x as pointer).address;
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
    ref_origin_min_addr((x as pointer).provenance);
    ref_origin_max_addr((x as pointer).provenance);
    assert (ref_origin(r) as pointer).provenance == ref_origin_provenance((r as pointer).provenance);
    assert (ref_origin(x) as pointer).provenance == ref_origin_provenance((x as pointer).provenance);
}
@*/

unsafe fn any_address<'a>(p: *const PhantomData<u8>) -> &'a PhantomData<u8>
//@ req true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ std::marker::close_ref_initialized_PhantomData::<u8>(r, 1); //~should_fail
    //@ leak ref_init_perm(_, _);
    &*p
    //@ leak ref_initialized(_);
}

unsafe fn valid_address<'a>(p: *const PhantomData<u8>) -> &'a PhantomData<u8>
//@ req is_valid_ref_address(p) == true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ same_address(r, p);
    //@ std::marker::close_ref_initialized_PhantomData::<u8>(r, 1);
    //@ leak ref_init_perm(_, _);
    &*p
    //@ leak ref_initialized(_);
}

fn main() {}
