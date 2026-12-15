// Approved 2026-12-15 (T1 fix). Reads of immutable Freeze statics at their own types get rustc's value (the statics builder's probes s1 and s7,
// ch28-statics-20261215-scratch). Each `//~should_fail` line must be refused: a wrong array element, a wrong tuple field, and a
// vacuity probe.

static POW10: [u64; 4] = [1, 10, 100, 1000];
static ROWS: [(u64, i16, i16); 2] = [(0xe61acf033d1a45df, -1087, -308), (0xab70fe17c79ac6ca, -1060, -300)];
static ONE: u32 = 7;

unsafe fn read_one(i: usize) -> u64
//@ req thread_token(?t) &*& i < 4;
//@ ens thread_token(t);
{
    POW10[i]
}

unsafe fn read_two() -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 10;
{
    POW10[1]
}

unsafe fn read_two_bad() -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 100; //~should_fail
{
    POW10[1]
}

unsafe fn read_row0() -> i16
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == -1087;
{
    ROWS[0].1
}

unsafe fn read_row0_bad() -> i16
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == -308; //~should_fail
{
    ROWS[0].1
}

unsafe fn read_row(i: usize) -> i16
//@ req thread_token(?t) &*& i < 2;
//@ ens thread_token(t);
{
    ROWS[i].2
}

unsafe fn read_scalar() -> u32
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 7;
{
    ONE
}

unsafe fn vacuity() -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = POW10[2];
    //@ assert false; //~should_fail
    x
}
