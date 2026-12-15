// Approved 2026-12-15 (T1 fix). The same read as the original, with a spec: accepted.
static S: (u8, u16, u8) = (1, 0x0302, 4);

pub unsafe fn f() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let c: &(u8, u8, u8, u8) = const { unsafe { &*(&raw const S as *const (u8, u8, u8, u8)) } };
    c.0
}

fn main() {}
