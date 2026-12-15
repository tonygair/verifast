// T4, Approved 2026-12-15. G392: a Rust pointer to a Sized type has no metadata. With unwind paths checked, a call yields a fn_outcome<R>, and the R
// it returns gets that fact as well: the same as without (-ignore_unwind_paths). Run both ways. A byte-string literal is such a call
// (std::verifast::produce_const_ref), reached through fn_outcome_result. Pointers to unsized types, and ghost outcomes, get nothing.

/*@

fix fat(len: usize) -> *u8 { pointer_ctor(number_provenance(1), 1, pointer_metadata_of_len(len)) as *u8 }

// A ghost outcome is not a value of real code: no fact.
lem ghost_outcome(len: usize)
    req true;
    ens true;
{
    let o = returning(fat(len));
    assert (fn_outcome_result(o) as pointer).metadata == pointer_metadata_none; //~should_fail
}

lem ghost_outcome_param(o: fn_outcome<*u8>)
    req true;
    ens true;
{
    assert (fn_outcome_result(o) as pointer).metadata == pointer_metadata_none; //~should_fail
}

@*/

// A thin pointer from a literal: no metadata, in both runs.
fn byte_string_literal() {
    let l: &'static [u8; 2] = b"0.";
    //@ assert (l as pointer).metadata == pointer_metadata_none;
    //@ leak <&'static [u8; 2]>.own(_, l);
}

// A &str literal is a fat pointer: nothing is known about its metadata from G392.
fn str_literal() {
    let s: &'static str = "ab";
    //@ assert (s as pointer).metadata == pointer_metadata_none; //~should_fail
}

unsafe fn id<T: ?Sized>(x: *const T) -> *const T
//@ req true;
//@ ens result == x;
//@ on_unwind_ens true;
{
    x
}

// A call returning a pointer to a slice: nothing about its metadata.
unsafe fn slice_result(x: *const [u8])
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let r = id::<[u8]>(x);
    //@ assert (r as pointer).metadata == pointer_metadata_none; //~should_fail
}

// A call returning a pointer to a Sized type: no metadata.
unsafe fn thin_result(x: *const u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let r = id::<u8>(x);
    //@ assert (r as pointer).metadata == pointer_metadata_none;
}

fn main() {}
