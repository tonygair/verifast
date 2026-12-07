// SOUNDNESS (G303, G307). `init_ref_share` makes a reference from a share. So a share must not hold at a bad address, or without the memory.
#![allow(dead_code)]

#[repr(align(64))]
pub struct Aligned { pub x: u8 }
pub struct Private { x: u64 }

/*@
lem aligned(k: lifetime_t, t: thread_id_t, p: *Aligned)
    req [_]frac_borrow(k, u8_full_borrow_content(t, &(*p).x)) &*& pointer_within_limits(&(*p).x) == true;
    ens [_](<Aligned>.share)(k, t, p);
{
    close <Aligned>.share(k, t, p); //~should_fail
    leak <Aligned>.share(k, t, p);
}

lem private(k: lifetime_t, t: thread_id_t, p: *Private)
    req true;
    ens [_](<Private>.share)(k, t, p);
{
    close <Private>.share(k, t, p); //~should_fail
    leak <Private>.share(k, t, p);
}

// What stays possible: from the memory, or from a reference.
lem aligned_from_memory(k: lifetime_t, t: thread_id_t, p: *Aligned)
    nonghost_callers_only
    req full_borrow(k, <Aligned>.full_borrow_content(t, p)) &*& [?q]lifetime_token(k);
    ens [_](<Aligned>.share)(k, t, p) &*& [q]lifetime_token(k);
{
    produce_type_interp::<Aligned>();
    share_full_borrow::<Aligned>(k, t, p);
    leak type_interp::<Aligned>();
}

lem private_from_ref(k: lifetime_t, t: thread_id_t, p: *Private)
    req [_]frac_borrow(k, ref_initialized_(p));
    ens [_](<Private>.share)(k, t, p);
{
    close_shareable_place(k, p);
    close <Private>.share(k, t, p);
    leak <Private>.share(k, t, p);
}
@*/
fn main() {}
