// verifast_options{extern_spec:std=extern_spec_raw_slice.rsspec}

// Specs for the methods of raw slices: `impl<T> *const [T]` in this test's .rsspec file, and `impl<T> *mut [T]` in std/lib.rsspec.

fn empty_mut<T>(s: *mut [T]) -> bool
//@ req true;
//@ ens result == (s.len() == 0);
//@ on_unwind_ens false;
{
    s.is_empty()
}

unsafe fn empty_const<T>(s: *const [T]) -> bool
//@ req true;
//@ ens result == (s.len() == 0); //~should_fail
//@ on_unwind_ens false;
{
    s.is_empty()
}

// Not the spec for raw slices: a method of the slice itself.
// (At u8: for a T in general, the share does not show that the memory is there; see std::slice::elems_frac_borrowed.)
fn empty_slice<'a>(s: &'a [u8]) -> bool
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, s);
//@ ens [q]lifetime_token('a) &*& result == (s.len() == 0);
//@ on_unwind_ens false;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q));
    let r = s.is_empty();
    //@ open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    r
}

fn main() {}
