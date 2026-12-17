// With -ignore_unwind_paths no unwind path is checked, so the ghost steps of an `on_unwind` would be neither run nor even
// type-checked (attack C05: before the fix round they were dropped, and `close NoSuchPred(nosuchvar)` verified). So an
// `on_unwind` is an ordinary error with -ignore_unwind_paths (run with a check of the reason). With unwind paths checked, the
// `assert false` is refused (see on_unwind_ghost.rs, attack 14).

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

unsafe fn f()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    may_panic_plain() /*@ on_unwind { assert false; } @*/;
}

fn main() {}
