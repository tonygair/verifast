// `&mut s[start..]` (IndexMut<RangeFrom<usize>> for [T]) and `s.fill(v)` (std/lib.rsspec), as Ch28's `round_up` uses them:
// `d[i + 1..].fill(b'0')`. The index panics unless start <= len and gives the elements from `start` on. `fill`'s contract is
// only for T = u8 (std's write_bytes: the bytes are written, nothing else, no panic) and says nothing about the values. For any
// other T it cannot be used: std then runs T's clone (see fill_dead.rs, the attack a1d, refused).

#![allow(dead_code)]

// Accepted: the tail from s on is filled; d's bytes come back.
unsafe fn zero_tail(d: &mut [u8], s: usize)
//@ req slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs;
//@ ens (d as *u8)[..d.len()] |-> ?ws &*& s <= d.len();
//@ on_unwind_ens (d as *u8)[..d.len()] |-> ?_;
{
    let tail = &mut d[s..];
    //@ assert tail as *u8 == d as *u8 + s &*& tail.len() == d.len() - s;
    //@ array_split(d as *u8, s);
    tail.fill(0);
    //@ array_join(d as *u8);
}

// UNSOUND if accepted: fill's contract says nothing about the values written.
unsafe fn zero_tail_claims_zero(d: &mut [u8], s: usize)
//@ req slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs;
//@ ens (d as *u8)[..s] |-> ?_ &*& (d as *u8 + s)[..d.len() - s] |-> ?ws &*& forall(ws, (eq)(0)) == true; //~should_fail
//@ on_unwind_ens (d as *u8)[..d.len()] |-> ?_;
{
    let tail = &mut d[s..];
    //@ array_split(d as *u8, s);
    tail.fill(0);
}

// UNSOUND if accepted: the index gives start <= len, not start < len.
unsafe fn range_from_claims_lt(d: &mut [u8], s: usize)
//@ req slice_ptr_valid::<u8>(d as *u8, d.len()) == true &*& (d as *u8)[..d.len()] |-> ?vs;
//@ ens (d as *u8)[..d.len()] |-> vs &*& s < d.len(); //~should_fail
//@ on_unwind_ens (d as *u8)[..d.len()] |-> vs;
{
    let _tail = &mut d[s..];
}

// UNSOUND if accepted: fill of bytes that are not there.
unsafe fn fill_not_there(d: &mut [u8])
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    d.fill(0); //~should_fail
}

// UNSOUND if accepted: fill at a type other than u8 (here u16, whose clone is trivial too, but the contract is only for u8).
unsafe fn fill_u16(d: &mut [u16])
//@ req (d as *u16)[..d.len()] |-> ?vs;
//@ ens (d as *u16)[..d.len()] |-> ?ws;
//@ on_unwind_ens (d as *u16)[..d.len()] |-> ?_;
{
    d.fill(0); //~should_fail
}

fn main() {}
