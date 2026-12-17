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
fn empty_slice<'a, T>(s: &'a [T]) -> bool
//@ req [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, s);
//@ ens [q]lifetime_token('a) &*& result == (s.len() == 0);
//@ on_unwind_ens false;
{
    //@ close std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
    let r = s.is_empty();
    //@ open std::slice::slice_alive::<T>(s as *T, s.len(), _);
    r
}

fn main() {}
