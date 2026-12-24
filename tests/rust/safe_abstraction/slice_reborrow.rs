// A shared reborrow `&*s` of a slice (`s: &[T]`) is a call of one of three contracts (see reborrow_slice_ref in bin/rust/aliasing.rsspec):
// the verifier picks the one for what the proof holds. Each asks for evidence that the elements are still there, and gives none.

// Default (generated) spec: the share of `s` and a part of the token of its lifetime.
fn slice_len(s: &[u8]) -> usize {
    let t: &[u8] = &*s;
    t.len()
}

// A part of the elements.
unsafe fn with_memory(s: &[u8]) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let t: &[u8] = &*s;
    t.len()
}

// The array_share of the elements, and a part of the token of its lifetime.
unsafe fn with_array_share<'a>(s: &'a [u8]) -> usize
//@ req [_]array_share::<u8>('a, ?th, s as *u8, s.len()) &*& [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& result == s.len();
{
    let t: &[u8] = &*s;
    t.len()
}

// Must fail: the memory is gone (freed, here: handed to a function that keeps it).
unsafe fn release(p: *const u8, n: usize)
//@ req (p as *u8)[..n] |-> ?vs;
//@ ens true;
{
    //@ leak (p as *u8)[..n] |-> vs;
}

unsafe fn after_free(s: &[u8]) -> usize
//@ req (s as *u8)[..s.len()] |-> ?bs;
//@ ens true;
{
    release(s.as_ptr(), s.len());
    let t: &[u8] = &*s; //~should_fail
    t.len()
}

// Must fail: a share, but the lifetime is not known to be alive (no part of its token).
unsafe fn lifetime_not_alive<'a>(s: &'a [u8]) -> usize
//@ req [_]array_share::<u8>('a, ?th, s as *u8, s.len());
//@ ens true;
{
    let t: &[u8] = &*s; //~should_fail
    t.len()
}

// Must fail: the share is of a lifetime that has ended (the loan is over).
unsafe fn after_loan_ended(s: &[u8]) -> usize
//@ req [_]array_share::<u8>(?k, ?th, s as *u8, s.len()) &*& lifetime_token(k);
//@ ens true;
{
    //@ end_lifetime(k);
    let t: &[u8] = &*s; //~should_fail
    t.len()
}

// Must fail: nothing at all.
unsafe fn nothing(s: &[u8]) -> usize
//@ req true;
//@ ens true;
{
    let t: &[u8] = &*s; //~should_fail
    t.len()
}

// Memory that covers the slice: a held array that starts before it and ends after it (here: the slice is its tail).
unsafe fn covered_tail(s: &[u8], u: &[u8]) -> usize
//@ req [?f](s as *u8)[..3] |-> ?bs &*& u as *u8 == s as *u8 + 1 &*& u.len() == 2;
//@ ens [f](s as *u8)[..3] |-> bs;
{
    let t: &[u8] = &*u;
    t.len()
}

// Must fail: the held memory covers only part of the slice (2 of its 3 bytes).
unsafe fn partly_covered(s: &[u8], u: &[u8]) -> usize
//@ req [?f](s as *u8)[..3] |-> ?bs &*& u as *u8 == s as *u8 + 1 &*& u.len() == 3;
//@ ens true;
{
    let t: &[u8] = &*u; //~should_fail
    t.len()
}

fn main() {}
