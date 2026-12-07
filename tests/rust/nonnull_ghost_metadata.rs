// SOUNDNESS (G391). A NonNull<u8> has a pointer without metadata. But a ghost `*u8` can have metadata, so `NonNull::new(p).as_ptr()` isn't always p. Otherwise all metadata
// would be the same.

/*@

fix to_u8(p: *_) -> *u8 { p }
fix fat(len: usize) -> *u8 { pointer_ctor(number_provenance(1), 1, pointer_metadata_of_len(len)) as *u8 }

lem by_lemma(len: usize)
    req true;
    ens true;
{
    let p = fat(len);
    number_provenance_limits(1);
    assert pointer_within_limits(p) == true;
    std::ptr::NonNull_as_ptr_new::<u8>(p); //~should_fail
}

// The lemma is also applied automatically.
lem automatically(len: usize)
    req true;
    ens true;
{
    let p = fat(len);
    number_provenance_limits(1);
    assert pointer_within_limits(p) == true;
    assert std::ptr::NonNull::new::<u8>(p).as_ptr() == p; //~should_fail
}

lem slice_pointer(p: *[u8])
    req p as pointer != null_pointer &*& pointer_within_limits(to_u8(p)) == true;
    ens true;
{
    assert std::ptr::NonNull::new::<u8>(to_u8(p)).as_ptr() == to_u8(p); //~should_fail
}

// The lemma for Sized types can't be used for slices.
lem sized_lemma_for_slice(p: *[u8])
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
    ens true;
{
    let v = std::ptr::NonNull::new::<[u8]>(p);
    std::ptr::NonNull_Sized_as_ptr::<[u8]>(v); //~should_fail
}

// Honest uses.

lem ok_slice<T>(p: *[T])
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
    ens std::ptr::NonNull::new::<[T]>(p).as_ptr() == p;
{}

lem ok_str(p: *str)
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
    ens std::ptr::NonNull::new::<str>(p).as_ptr() == p;
{}

lem ok_without_metadata<T>(p: *T)
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true &*& (p as pointer).metadata == pointer_metadata_none;
    ens std::ptr::NonNull::new::<T>(p).as_ptr() == p;
{}

lem ok_from_nonnull(v: std::ptr::NonNull<u8>)
    req true;
    ens (v.as_ptr() as pointer).metadata == pointer_metadata_none &*& std::ptr::NonNull::new::<u8>(v.as_ptr()).as_ptr() == v.as_ptr();
{
    std::ptr::NonNull_Sized_as_ptr::<u8>(v);
}

@*/

unsafe fn ok_real<T>(p: *const T)
//@ req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
//@ ens true;
{
    //@ assert std::ptr::NonNull::new::<T>(p).as_ptr() == p;
}

fn main() {}
