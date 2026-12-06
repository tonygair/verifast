// verifast_options{ignore_unwind_paths}

// Lemma ref_initialized_Array_elem: a shared reference to an array covers its elements.

use std::mem::MaybeUninit;
//@ use std::mem::MaybeUninit;

// `a.get_unchecked(i)` gives a reference to the element; calling a method on it reborrows that reference.
unsafe fn read_elem<T>(a: &[MaybeUninit<T>; 4], i: usize) -> T
/*@
req [?g]ref_initialized(a) &*& i < 4 &*&
    [?f](*(a as *MaybeUninit<T> + i) |-> ?u) &*& u.inner() == some(?v);
@*/
//@ ens [g]ref_initialized(a) &*& [f](*(a as *MaybeUninit<T> + i) |-> u) &*& result == v;
{
    //@ ref_initialized_Array_elem(a, i);
    (*a).get_unchecked(i).assume_init_read()
}

// The lemma gives no access to the element.
unsafe fn read_elem_no_access<T>(a: &[MaybeUninit<T>; 4], i: usize) -> T
//@ req [?g]ref_initialized(a) &*& i < 4;
//@ ens [g]ref_initialized(a);
{
    //@ ref_initialized_Array_elem(a, i);
    (*a).get_unchecked(i).assume_init_read() //~should_fail
}

/*@

lem out_of_bounds(a: *[u8; 4])
    req [1/2]ref_initialized(a);
    ens [1/2]ref_initialized(a);
{
    ref_initialized_Array_elem(a, 4); //~should_fail
}

// Not the full chunk, which could end a reference to the element.
lem not_full(a: *[u8; 4])
    req ref_initialized(a);
    ens ref_initialized(a) &*& ref_initialized::<u8>(a as *u8); //~should_fail
{
    ref_initialized_Array_elem(a, 0);
}

@*/

fn main() {}
