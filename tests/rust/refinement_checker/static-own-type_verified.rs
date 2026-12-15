// Approved 2026-12-15 (T1 fix). S.0 at S's own type, in both crates: the constants are equal (same static, same type).
static S: (u8, u16, u8) = (1, 0x0302, 4);

pub unsafe fn f() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1;
{
    let c: &(u8, u16, u8) = const { &S };
    c.0
}

fn main() {}
