// Approved 2026-12-15 (T1a link attributes). T1 v2 attack B09: another crate's weak-linkage static gets no value (a strong definition at link
// time replaces it: VeriFast proved `result == 1`, the linked program returned 2). The check is on the static itself, so it covers
// statics of other crates, where this crate's own-symbol check does not look. Control: the dependency's plain static is valued.

unsafe fn b09_weak() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    dep::T1FIX_DEP_WEAK[0] //~should_fail
}

unsafe fn plain() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    dep::PLAIN[0]
}

unsafe fn plain_false() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2; //~should_fail
{
    dep::PLAIN[0]
}

fn main() {}
