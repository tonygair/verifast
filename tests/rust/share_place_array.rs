// SOUNDNESS (G306). As share_place.rs, for an array without elements: there are no shares of elements to say anything about the address.
#![allow(dead_code)]

/*@
lem empty_array(k: lifetime_t, t: thread_id_t, p: *[u64; 0])
    req true;
    ens [_](<[u64; 0]>.share)(k, t, p);
{
    close array_share::<u64>(k, t, p as *u64, 0);
    close Array_share::<u64, 0>()(k, t, p); //~should_fail
    leak Array_share::<u64, 0>()(k, t, p);
}

// What stays possible.
lem empty_array_valid(k: lifetime_t, t: thread_id_t, p: *[u64; 0])
    req slice_ptr_valid::<u64>(p as *u64, 0) == true;
    ens [_](<[u64; 0]>.share)(k, t, p);
{
    close array_share::<u64>(k, t, p as *u64, 0);
    close Array_share::<u64, 0>()(k, t, p);
    leak Array_share::<u64, 0>()(k, t, p);
}
@*/
fn main() {}
