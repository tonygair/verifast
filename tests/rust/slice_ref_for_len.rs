// `.len()` and `.is_empty()` on a raw pointer or a `&mut` to a slice make a temporary shared slice. It needs no setup (see slice_ref_creation.rs), but the
// elements have to be there. This holds only if the call is the only use of the new slice.
#![allow(dangerous_implicit_autorefs)]

// ---- Accepted

unsafe fn len_of_mut<T>(x: &mut [T]) -> usize
//@ req [?f](x as *T)[..x.len()] |-> ?vs &*& slice_ptr_valid::<T>(x as *T, x.len()) == true;
//@ ens [f](x as *T)[..x.len()] |-> vs &*& result == x.len();
//@ on_unwind_ens false;
{
    x.len()
}

unsafe fn is_empty_of_mut(x: &mut [u8]) -> bool
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs &*& result == (x.len() == 0);
//@ on_unwind_ens false;
{
    x.is_empty()
}

unsafe fn len_of_raw(x: *mut [u8]) -> usize
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs &*& result == x.len();
//@ on_unwind_ens false;
{
    (*x).len()
}

// The pointer itself has a length too. No slice is made, so nothing is needed.
unsafe fn len_of_pointer(x: *mut [u8]) -> usize
//@ req true;
//@ ens result == x.len();
//@ on_unwind_ens false;
{
    x.len()
}

// ---- Refused

unsafe fn no_elements(x: &mut [u8]) -> usize
//@ req slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    x.len() //~should_fail
}

unsafe fn no_elements_is_empty(x: &mut [u8]) -> bool
//@ req slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    x.is_empty() //~should_fail
}

// An empty slice has no elements to show that its address is not null and is aligned.
unsafe fn empty_at_null(x: *mut [u32]) -> usize
//@ req x.len() == 0 &*& (x as *u32)[..0] |-> ?vs;
//@ ens (x as *u32)[..0] |-> vs;
//@ on_unwind_ens false;
{
    (*x).len() //~should_fail
}

// A limit: this makes a slice, and from that a second one for the call. Only the second one is used for the length alone.
unsafe fn two_references(x: *mut [u8]) -> usize
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs;
//@ on_unwind_ens false;
{
    (&*x).len() //~should_fail
}

// A variable can be used again, so it needs the setup.
unsafe fn variable(x: *mut [u8]) -> usize
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs;
//@ on_unwind_ens false;
{
    let s = &*x; //~should_fail
    s.len()
}

fn len(x: &[u8]) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    0
}

// Another fn with that name.
unsafe fn other_len(x: *mut [u8]) -> usize
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs;
//@ on_unwind_ens false;
{
    len(&*x) //~should_fail
}

trait Len {
    fn is_empty(&self, n: usize) -> bool;
}

impl Len for [u8] {
    fn is_empty(&self, n: usize) -> bool
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {
        true
    }
}

// A method with that name, of a trait of this crate.
unsafe fn trait_is_empty(x: *mut [u8]) -> bool
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs;
//@ on_unwind_ens false;
{
    Len::is_empty(&*x, 0) //~should_fail
}

// Something happens between the borrow and the call: the elements are given away.
unsafe fn in_between(x: *mut [u8]) -> usize
//@ req [?f](x as *u8)[..x.len()] |-> ?vs &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true;
//@ ens [f](x as *u8)[..x.len()] |-> vs;
//@ on_unwind_ens false;
{
    <[u8]>::len({ let s = &*x; len_of_pointer(x); s }) //~should_fail
}

fn main() {}
