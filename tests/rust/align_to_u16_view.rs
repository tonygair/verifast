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

fn main() {}
