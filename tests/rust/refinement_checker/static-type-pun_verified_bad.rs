// Approved 2026-12-15 (T1 fix). S.0 at S's own type: 1, which VeriFast (with T1) proves. The original reads 2 at the same address, so this must
// not refine the original. Before the fix the refinement checker compared only the static's path (`StaticPtr S`), not the
// constants' types, and accepted it.
static S: (u8, u16, u8) = (1, 0x0302, 4);

pub unsafe fn f() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    let c: &(u8, u16, u8) = const { &S };
    c.0
}

fn main() {}
