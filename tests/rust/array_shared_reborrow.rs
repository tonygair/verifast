// An implicit shared reborrow `&*r` of an array behind a shared reference r (rustc makes one for `r.len()`, or to pass r on)
// asks for the array's share at some lifetime k, as the generated contract of a safe fn gives it, and a token for k
// (reborrow_array_ref_implicit in bin/rust/rust_belt/aliasing.rsspec), not for `ref_initialized_`, which no lemma makes from a
// share. Other reborrows are unchanged.

#![allow(dead_code)]

unsafe fn takes_slice(s: &[u8]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_array<const N: usize>(a: &[u8; N]) -> usize
//@ req true;
//@ ens true;
{
    0
}

unsafe fn takes_u32_ref(x: &u32)
//@ req true;
//@ ens true;
{
}

// Verified: a const generic N, passed on as an array. The share and the token are given back.
unsafe fn pass_const<'a, const N: usize>(r: &'a [u8; N]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, int_of_const(typeid(N))) &*& [?q]lifetime_token('a);
//@ ens [_]array_share::<u8>('a, t, r as *u8, int_of_const(typeid(N))) &*& [q]lifetime_token('a);
{
    takes_array(r)
}

// Verified: a fixed N, with a slice method.
unsafe fn len_fixed<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    r.len()
}

// Verified: a fixed N, passed on as a slice.
unsafe fn pass_fixed<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_slice(r)
}

// Verified: N = 0.
unsafe fn pass_empty<'a>(r: &'a [u8; 0]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 0) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    takes_slice(r)
}

// Verified: the share as `<[u8; 4]>.share` (Array_share), opened.
unsafe fn type_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [_](<[u8; 4]>.share('a, ?t, r)) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
    //@ open Array_share::<u8, 4>()('a, t, r);
    r.len()
}

// Verified, without ghost code: safe fns. The generated contract gives the share and a token for 'a.
fn safe_const<'a, const N: usize>(r: &'a [u8; N]) -> usize {
    unsafe { takes_array(r) }
}

fn safe_fixed(r: &[u8; 4]) -> usize {
    r.len()
}

fn safe_empty(r: &[u8; 0]) -> usize {
    r.len()
}

// Verified: a token for a lifetime that 'a outlives is traded for one for 'a.
unsafe fn traded<'a, 'b>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true;
//@ ens [q]lifetime_token('b);
{
    //@ let q1 = lifetime_token_trade('b, q, 'a);
    let n = r.len();
    //@ lifetime_token_trade_back(q1, 'a);
    n
}

// Verified: a caller that holds the whole token for 'a passes a part on, and gets it back.
unsafe fn caller<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& lifetime_token('a);
//@ ens lifetime_token('a);
{
    pass_const(r)
}

// Refused: no token.
unsafe fn no_token<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the lifetime has ended.
unsafe fn ended<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& lifetime_token('a);
//@ ens true;
{
    //@ end_lifetime('a);
    r.len() //~should_fail
}

// Refused: N = 0, and the lifetime has ended.
unsafe fn ended_empty<'a>(r: &'a [u8; 0]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 0) &*& lifetime_token('a);
//@ ens true;
{
    //@ end_lifetime('a);
    r.len() //~should_fail
}

// Refused: the share is at another lifetime than the token.
unsafe fn other_lifetime<'a, 'b>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('b);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: no share.
unsafe fn no_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the share is of fewer elements.
unsafe fn short_share<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 3) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Refused: the reborrow gives no chunk.
unsafe fn no_new_chunk<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let n = r.len();
    //@ assert [_]frac_borrow(_, ref_initialized_(r)); //~should_fail
    n
}

// Refused: a reference r made from a raw pointer, given back (end_ref_readonly), the array written through the pointer, and
// then `r.len()`. Undefined behaviour: the write disables r, and the reborrow reads through it. There is no share to give.
fn after_write() -> usize
//@ req true;
//@ ens true;
{
    let mut a = [1u8, 2, 3, 4];
    let p: *mut [u8; 4] = &raw mut a;
    unsafe {
        //@ array_to_Array::<u8, 4>(p);
        //@ let x = precreate_ref::<[u8; 4]>(p);
        //@ init_ref_readonly(x, 1/2);
        let r: &[u8; 4] = &*p;
        //@ end_ref_readonly(r);
        //@ Array_to_array::<u8, 4>(p);
        (*p)[0] = 9;
        r.len() //~should_fail
    }
}

// Unchanged: a shared borrow of an array behind a `&mut` is a reference creation, which the share and the token do not give.
unsafe fn behind_mut<'a>(r: &'a mut [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens true;
{
    r.len() //~should_fail
}

// Unchanged: an explicit reborrow still asks for ref_initialized.
unsafe fn explicit<'a>(r: &'a [u8; 4]) -> usize
//@ req [_]array_share::<u8>('a, ?t, r as *u8, 4) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let s: &[u8; 4] = &*r; //~should_fail
    s.len()
}

// Unchanged: an implicit reborrow of a value that is not an array still asks for ref_initialized_.
unsafe fn not_an_array<'a>(x: &'a u32)
//@ req [_]u32_share('a, ?t, x) &*& [?q]lifetime_token('a);
//@ ens true;
{
    takes_u32_ref(x) //~should_fail
}

fn main() {}
