// Approved 2026-12-15 (T1 fix). A `static` whose type has an `UnsafeCell` (here `AtomicU64`) is not Freeze, so it gets no value: a reference to
// it carries no points-to. From the statics builder's probe s6 (there, the true claim `CELL.load(..) == 5` was refused).

use std::sync::atomic::AtomicU64;

static CELL: AtomicU64 = AtomicU64::new(5);

unsafe fn cell_has_no_value()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let r: &AtomicU64 = &CELL;
    //@ assert [_](*r |-> ?v); //~should_fail
}
