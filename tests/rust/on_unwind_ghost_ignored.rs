// With -ignore_unwind_paths no unwind path is checked, so the ghost steps of an `on_unwind` are dropped: this verifies
// there (and is refused with unwind paths checked, see on_unwind_ghost.rs, attack 14). A package that is verified in
// both modes checks the steps in the other mode.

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
