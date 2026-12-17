// verifast_options{ignore_unwind_paths}

// Lemmas open_ref_initialized_Array_elem and close_ref_initialized_Array_elem: a shared reference to an array covers its elements.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;

// `a.get_unchecked(i)` gives a reference to the element; calling a method on it reborrows that reference.
// get_unchecked asks for the whole array, and assume_init_read for the element: half of the permission for each.
unsafe fn read_elem<T>(a: &[MaybeUninit<T>; 4], i: usize) -> T
/*@
req [?g]ref_initialized(a) &*& i < 4 &*&
    [?f](a as *MaybeUninit<T>)[..4] |-> ?us &*& [?h](*(a as *MaybeUninit<T> + i) |-> ?u) &*& u.inner() == some(?v);
@*/
//@ ens [g]ref_initialized(a) &*& [f](a as *MaybeUninit<T>)[..4] |-> us &*& [h](*(a as *MaybeUninit<T> + i) |-> u) &*& result == v;
{
    //@ open_ref_initialized_Array_elem(a, i, 1/2);
    let r = (*a).get_unchecked(i).assume_init_read();
    //@ close_ref_initialized_Array_elem(a, i);
    r
}

// The lemma gives no access to the element.
unsafe fn read_elem_no_access<T>(a: &[MaybeUninit<T>; 4], i: usize) -> T
//@ req [?g]ref_initialized(a) &*& i < 4 &*& [?f](a as *MaybeUninit<T>)[..4] |-> ?us;
//@ ens true;
{
    //@ open_ref_initialized_Array_elem(a, i, 1/2);
    (*a).get_unchecked(i).assume_init_read() //~should_fail
}

/*@

lem out_of_bounds(a: *[u8; 4])
    req [1/2]ref_initialized(a);
    ens true;
{
    open_ref_initialized_Array_elem(a, 4, 1/2); //~should_fail
}

// The array's permission is not given back while a part of the element's is elsewhere.
lem part(a: *[u8; 4])
    req ref_initialized(a);
    ens ref_initialized(a) &*& [1/2]ref_initialized::<u8>(a as *u8 + 0); //~should_fail
{
    open_ref_initialized_Array_elem(a, 0, 1/2);
    close_ref_initialized_Array_elem(a, 0);
}

// Nor for another element
lem other(a: *[u8; 4])
    req ref_initialized(a);
    ens ref_initialized(a);
{
    open_ref_initialized_Array_elem(a, 0, 1/2);
    close_ref_initialized_Array_elem(a, 1); //~should_fail
}

@*/

// SOUNDNESS: the reference to the element must not outlive the memory. With the first version of the lemma, which gave a dummy fraction
// for the element and kept the array's, this verified.
unsafe fn free_before_close()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u32>();
    let b = alloc(layout);
    if b.is_null() {
        handle_alloc_error(layout);
    }
    //@ div_rem_nonneg(b as usize, 1);
    std::ptr::write_bytes(b, 7, 4);
    let q = b as *mut [u8; 4];
    //@ array_to_Array::<u8, 4>(q);
    //@ let r = precreate_ref(q);
    //@ init_ref_readonly(r, 1/2);
    let a: &[u8; 4] = &*q;
    //@ open_ref_initialized_Array_elem::<u8, 4>(r, 0, 1/2);
    //@ end_ref_readonly(r); //~should_fail
    //@ Array_to_array::<u8, 4>(q);
    //@ array_to_array_(b);
    dealloc(b, layout);
    //@ reborrow_ref_::<u8>(r as *u8 + 0);
    let _e: &u8 = &(*a)[0];
}

unsafe fn free_after_close()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u32>();
    let b = alloc(layout);
    if b.is_null() {
        handle_alloc_error(layout);
    }
    //@ div_rem_nonneg(b as usize, 1);
    std::ptr::write_bytes(b, 7, 4);
    let q = b as *mut [u8; 4];
    //@ array_to_Array::<u8, 4>(q);
    //@ let r = precreate_ref(q);
    //@ init_ref_readonly(r, 1/2);
    let a: &[u8; 4] = &*q;
    //@ open_ref_initialized_Array_elem::<u8, 4>(r, 0, 1/2);
    //@ close_ref_initialized_Array_elem::<u8, 4>(r, 0);
    //@ end_ref_readonly(r);
    //@ Array_to_array::<u8, 4>(q);
    //@ array_to_array_(b);
    dealloc(b, layout);
    //@ reborrow_ref_::<u8>(r as *u8 + 0); //~should_fail
    let _e: &u8 = &(*a)[0];
}

// The same through MaybeUninit::assume_init_ref: an array of MaybeUninit, as in the nodes of BTreeMap.
unsafe fn assume_init_ref_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let b = alloc(layout);
    if b.is_null() {
        handle_alloc_error(layout);
    }
    let q = b as *mut [MaybeUninit<u8>; 1];
    //@ open array_(b, 1, _);
    *b = 7;
    //@ std::mem::close_MaybeUninit(b as *MaybeUninit<u8>);
    //@ open array_(b + 1, 0, _);
    //@ close array(b as *MaybeUninit<u8> + 1, 0, nil);
    //@ close array(b as *MaybeUninit<u8>, 1, _);
    //@ array_to_Array::<MaybeUninit<u8>, 1>(q);
    //@ let r = precreate_ref(q);
    //@ init_ref_readonly(r, 1/2);
    let a: &[MaybeUninit<u8>; 1] = &*q;
    //@ open_ref_initialized_Array_elem::<MaybeUninit<u8>, 1>(r, 0, 1/2);
    //@ Array_to_array::<MaybeUninit<u8>, 1>(r);
    //@ open [1/4]array::<MaybeUninit<u8>>(r as *MaybeUninit<u8>, 1, _);
    let e: &u8 = (*a).get_unchecked(0).assume_init_ref();
    //@ close [1/4]array::<MaybeUninit<u8>>(r as *MaybeUninit<u8>, 1, _);
    //@ array_to_Array::<MaybeUninit<u8>, 1>(r);
    //@ std::mem::close_ref_initialized_MaybeUninit::<u8>(r as *MaybeUninit<u8> + 0);
    //@ close_ref_initialized_Array_elem::<MaybeUninit<u8>, 1>(r, 0);
    //@ end_ref_readonly(r);
    //@ Array_to_array::<MaybeUninit<u8>, 1>(q);
    //@ open array(q as *MaybeUninit<u8>, 1, _);
    //@ std::mem::open_MaybeUninit(q as *MaybeUninit<u8>);
    //@ open array(q as *MaybeUninit<u8> + 1, 0, _);
    //@ close array_(b + 1, 0, nil);
    //@ close array_(b, 1, _);
    dealloc(b, layout);
    let _e2: &u8 = &*e; //~should_fail
}

unsafe fn assume_init_ref_not_closed(a: &[MaybeUninit<u8>; 1])
//@ req ref_initialized(a) &*& [1/4](a as *MaybeUninit<u8>)[..1] |-> ?us &*& [1/4](*(a as *MaybeUninit<u8> + 0) |-> ?u) &*& u.inner() == some(?v);
//@ ens ref_initialized(a) &*& [1/4](a as *MaybeUninit<u8>)[..1] |-> us &*& [1/4](*(a as *MaybeUninit<u8> + 0) |-> u);
{
    //@ open_ref_initialized_Array_elem(a, 0, 1/2);
    let _e: &u8 = (*a).get_unchecked(0).assume_init_ref();
    //@ close_ref_initialized_Array_elem(a, 0); //~should_fail
}

fn main() {}
