// verifast_options{ignore_ref_creation}

// Tests for CharIndices::as_str, the None arms of CharIndices::next / next_back (the remaining string and the
// offset do not change) and the lemma CharIndices_upcast, in bin/rust/std/lib.rsspec.

// as_str over "aé": all three bytes, then the two of 'é' after next() takes 'a'.
unsafe fn remaining(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
{
    let mut it = s.char_indices();
    let n0 = it.as_str().len();
    //@ assert n0 == 3;
    let (i, c) = it.next().unwrap_unchecked();
    let n1 = it.as_str().len();
    //@ assert n1 == 2 &*& i == 0;
    //@ assert *&it |-> ?ci1 &*& ci1.as_str() as *u8 == s as *u8 + 1;
}

unsafe fn remaining_wrong(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
{
    let mut it = s.char_indices();
    let (i, c) = it.next().unwrap_unchecked();
    let n1 = it.as_str().len();
    //@ assert n1 == 3; //~should_fail
}

// On an empty string, next() and next_back() give None and leave the model unchanged.
unsafe fn none_keeps(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [];
//@ ens [f](s as *u8)[..s.len()] |-> [];
{
    let mut it = s.char_indices();
    let r1 = it.next();
    //@ assert r1 == std::option::Option::None &*& *&it |-> ?ci1 &*& ci1.as_str() as *u8 == s as *u8 &*& ci1.offset() == 0;
    let r2 = it.next_back();
    //@ assert r2 == std::option::Option::None &*& *&it |-> ?ci2 &*& ci2.as_str().len() == 0 &*& ci2.offset() == 0;
}

unsafe fn none_keeps_wrong(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [];
//@ ens [f](s as *u8)[..s.len()] |-> [];
{
    let mut it = s.char_indices();
    let r1 = it.next();
    //@ assert *&it |-> ?ci1 &*& ci1.offset() == 1; //~should_fail
}

/*@

lem upcast_keeps<'a0, 'a1>(ci: std::str::CharIndices<'a0>)
    req true;
    ens upcast::<std::str::CharIndices<'a0>, std::str::CharIndices<'a1>>(ci).offset() == ci.offset();
{
    std::str::CharIndices_upcast::<'a0, 'a1>(ci);
}

lem upcast_wrong<'a0, 'a1>(ci: std::str::CharIndices<'a0>)
    req true;
    ens upcast::<std::str::CharIndices<'a0>, std::str::CharIndices<'a1>>(ci).offset() == ci.offset() + 1; //~should_fail
{
    std::str::CharIndices_upcast::<'a0, 'a1>(ci);
}

@*/

fn main() {}
