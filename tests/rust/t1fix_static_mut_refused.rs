// Approved 2026-12-15 (T1 fix). A `static mut` gets no value (it can be written), and reading it is refused. From the statics builder's probe s7.

static mut MUTABLE: [u64; 2] = [3, 4];

unsafe fn read_mut_value() -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 3;
{
    MUTABLE[0] //~should_fail
}
