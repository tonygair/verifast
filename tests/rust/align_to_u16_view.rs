#![allow(invalid_reference_casting)]
#![allow(dead_code)]
// S19/S19b (trusted specs in bin/rust/std/lib.rsspec): `align_to::<u16>` gives the middle as u16s with a u16_view token
// that records the original bytes AND the u16 values given; u16s_to_u8s gives the bytes back only for those same values.

// Should pass: the middle is only read; the bytes come back unchanged.
unsafe fn read_only(s: &[u8]) -> u8
//@ req s.len() == 8 &*& (s as *u8)[..s.len()] |-> ?bs &*& bs == [0, 0, 0, 0, 0, 0, 0, 0];
//@ ens result == 0;
{
    let (a, m, c) = s.align_to::<u16>();
    //@ std::slice::u16s_to_u8s(m as *u16, m.len());
    if m.len() == 0 {
        //@ leak (a as *u8)[..a.len()] |-> ?va &*& (m as *u8)[..2 * m.len()] |-> ?vm &*& (c as *u8)[..c.len()] |-> ?vc;
        return 0;
    }
    //@ open array::<u8>(m as *u8, _, _);
    let r = *(m as *const [u16] as *const u8);
    //@ leak (a as *u8)[..a.len()] |-> ?va &*& (m as *u8 + 1)[..2 * m.len() - 1] |-> ?vm &*& (c as *u8)[..c.len()] |-> ?vc;
    //@ leak *(m as *u8) |-> ?v0;
    r
}

// Must fail (the hole the second amendment closes, found by an attack round 2026-12-19): with the whole fraction the
// middle is written, then the u16 view is given back with the new values. Before the amendment this was accepted and
// VeriFast proved `result == 0`; at run time the function returns 255.
unsafe fn write_then_give_back(s: &[u8]) -> u8
//@ req s.len() == 8 &*& (s as *u8)[..s.len()] |-> ?bs &*& bs == [0, 0, 0, 0, 0, 0, 0, 0];
//@ ens result == 0;
{
    let (a, m, c) = s.align_to::<u16>();
    let q = m as *const [u16] as *mut u16;
    if m.len() == 0 {
        //@ std::slice::u16s_to_u8s(m as *u16, m.len());
        //@ leak (a as *u8)[..a.len()] |-> ?va &*& (m as *u8)[..2 * m.len()] |-> ?vm &*& (c as *u8)[..c.len()] |-> ?vc;
        return 0;
    }
    *q = 0xFFFF;
    //@ std::slice::u16s_to_u8s(m as *u16, m.len()); //~should_fail
    //@ open array::<u8>(m as *u8, _, _);
    let r = *(q as *const u8);
    //@ leak (a as *u8)[..a.len()] |-> ?va &*& (m as *u8 + 1)[..2 * m.len() - 1] |-> ?vm &*& (c as *u8)[..c.len()] |-> ?vc;
    //@ leak *(m as *u8) |-> ?v0;
    r
}

// Must fail (G428): an empty slice at an odd address. std returns dangling empty middle and suffix there; before the
// amendment S19 said the middle is at `self` and even, a contradiction, and VeriFast proved this false `ens` (the function
// returns 255 for such a slice).
unsafe fn odd_empty_proves_anything(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < f;
//@ ens result == 0; //~should_fail
{
    if s.len() == 0 && (s as *const [u8] as *const u8 as usize) % 2 == 1 {
        let (_a, _m, _c) = s.align_to::<u16>();
        return 255;
    }
    //@ leak [f](s as *u8)[..s.len()] |-> bs;
    0
}

// Must fail (G428): the middle of an empty slice need not be at `self`.
unsafe fn empty_middle_at_self(s: &[u8]) -> bool
//@ req s.len() == 0 &*& [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < f;
//@ ens result == true; //~should_fail
{
    let (_a, m, _c) = s.align_to::<u16>();
    let b = m.as_ptr() as *const u8 == s.as_ptr();
    //@ leak std::slice::u16_view::<u8, u16>(_, _, _, _, _) &*& [_](_a as *u8)[.._a.len()] |-> _ &*& [_](m as *u16)[..m.len()] |-> _ &*& [_](_c as *u8)[.._c.len()] |-> _;
    b
}

fn main() {}
