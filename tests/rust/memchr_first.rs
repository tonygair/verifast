#![feature(slice_internals)]
// The std spec of core::slice::memchr::memchr says the FIRST index holding `x`, or None if no byte holds it.
// Callers can use that; and claims the spec does not give (a later index, None when a byte holds x) are refused.

// The whole contract, as a caller sees it.
unsafe fn find(x: u8, s: &[u8]) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
/*@
ens [f](s as *u8)[..s.len()] |-> bs &*& result <= s.len() &*&
    if result == s.len() { !mem(x, bs) } else { nth(result, bs) == x &*& !mem(x, take(result, bs)) };
@*/
{
    match core::slice::memchr::memchr(x, s) {
        Some(i) => i,
        None => s.len(),
    }
}

// Two nuls, at 1 and 2: the first one is returned.
unsafe fn first_of_two(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& bs == [1, 0, 0];
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    let r = core::slice::memchr::memchr(0, s);
    match r {
        Some(i) => {
            //@ if i == 0 {} else if i == 1 {} else {}
            //@ assert i == 1;
        }
        None => {
            //@ assert false;
        }
    }
}

// MUST FAIL: the later nul (index 2) is not what memchr gives.
unsafe fn claims_later(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& bs == [1, 0, 0];
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    let r = core::slice::memchr::memchr(0, s);
    match r {
        Some(i) => {
            //@ assert i == 2; //~should_fail
        }
        None => {}
    }
}

// MUST FAIL: a slice holding a nul does not give None.
unsafe fn claims_none(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& bs == [1, 0, 0];
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    let r = core::slice::memchr::memchr(0, s);
    //@ assert r == std::option::Option::None; //~should_fail
}

// No nul: None.
unsafe fn none_when_absent(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& bs == [1, 2, 3];
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    let r = core::slice::memchr::memchr(0, s);
    //@ assert [f](s as *u8)[..s.len()] |-> ?bs1 &*& length(bs1) == s.len();
    match r {
        Some(i) => {
            //@ assert s.len() == 3;
            //@ assert 0 <= i;
            //@ if i == 0 {} else if i == 1 {} else if i == 2 {} else { assert false; }
            //@ assert false;
        }
        None => {}
    }
}

// MUST FAIL: the result is not any index that holds x; e.g. a match is not promised to be the last one.
unsafe fn claims_last(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    let r = core::slice::memchr::memchr(0, s);
    match r {
        Some(i) => {
            //@ assert !mem(0, drop(i + 1, bs)); //~should_fail
        }
        None => {}
    }
}

fn main() {}
