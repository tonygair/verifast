// SOUNDNESS (G395). The address of a NonNull is never 0. A ghost slice pointer with address 0 and a length is not the null pointer, but `NonNull::new(p).as_ptr()` isn't p.
// Otherwise all lengths would be the same.

/*@

fix at_zero(len: usize) -> pointer { pointer_ctor(null_pointer_provenance, 0, pointer_metadata_of_len(len)) }

lem slice_by_lemma(len: usize)
    req at_zero(len) != null_pointer;
    ens true;
{
    std::ptr::NonNull_as_ptr_new_slice::<u8>(at_zero(len) as *[u8]); //~should_fail
}

lem str_by_lemma(len: usize)
    req at_zero(len) != null_pointer;
    ens true;
{
    std::ptr::NonNull_as_ptr_new_str(at_zero(len) as *str); //~should_fail
}

// The lemmas are also applied automatically.
lem slice_automatically(p: *[u8])
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
    ens true;
{
    assert std::ptr::NonNull::new::<[u8]>(p).as_ptr() == p; //~should_fail
}

lem str_automatically(p: *str)
    req p as pointer != null_pointer &*& pointer_within_limits(p) == true;
    ens true;
{
    assert std::ptr::NonNull::new::<str>(p).as_ptr() == p; //~should_fail
}

// Honest use: a slice pointer with another address.
lem ok_slice_at_one(len: usize)
    req true;
    ens true;
{
    let p = pointer_ctor(number_provenance(1), 1, pointer_metadata_of_len(len)) as *[u8];
    number_provenance_limits(1);
    std::ptr::NonNull_as_ptr_new_slice::<u8>(p);
    assert std::ptr::NonNull::new::<[u8]>(p).as_ptr() == p;
}

@*/

fn main() {}
