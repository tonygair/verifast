// A contract for C's strlen, as the run-time branch of core's CStr strlen (library/core/src/ffi/c_str.rs) declares it.
// It is extern "C", so VeriFast cannot check it: the contract is TRUSTED. It asks for read access to exactly the bytes up to
// and including the first nul (is_cstr: the only nul is the last byte), so the caller must show a nul exists and C's strlen
// gets no permission to read beyond it; the result is the index of that nul.
// (core declares `s: *const c_char`; here it is `*const u8`, the same type where c_char is u8, as on aarch64-unknown-linux-gnu.)

/*@

fix is_cstr(bs: list<u8>) -> bool {
    match bs {
        nil => false,
        cons(b, bs0) => if b == 0 { bs0 == nil } else { is_cstr(bs0) }
    }
}

@*/

// VeriFast (acb3ca13) cannot attach a contract to a declaration in an `extern` block (a spec there is a parse error, and a
// call of a foreign fn is "No such function"). So the contract is on a Rust fn whose body is just the foreign call, and
// that fn is marked assume_correct (needs -allow_assume): its body is not verified. That is the whole trusted part.
unsafe fn c_strlen(s: *const u8) -> usize
//@ req [?f]s[..?n] |-> ?bs &*& is_cstr(bs) == true;
//@ ens [f]s[..n] |-> bs &*& result == n - 1;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe extern "C" {
        fn strlen(s: *const u8) -> usize;
    }
    strlen(s)
}

// "hi\0": 2.
unsafe fn three(s: *const u8)
//@ req [?f]s[..3] |-> ?bs &*& bs == [104, 105, 0];
//@ ens [f]s[..3] |-> bs;
{
    let n = c_strlen(s);
    //@ assert n == 2;
}

// A nul at the start: 0. Only the one byte is needed.
unsafe fn empty(s: *const u8)
//@ req [?f]s[..1] |-> [0];
//@ ens [f]s[..1] |-> [0];
{
    let n = c_strlen(s);
    //@ assert n == 0;
}

// MUST FAIL: an unterminated buffer (no nul in the bytes the caller can read) is refused.
unsafe fn unterminated(s: *const u8)
//@ req [?f]s[..2] |-> ?bs &*& bs == [104, 105];
//@ ens [f]s[..2] |-> bs;
{
    let n = c_strlen(s); //~should_fail
}

// MUST FAIL: bytes past the first nul cannot be handed over as part of the string (C's strlen is not allowed to read them,
// and the result is not their length).
unsafe fn past_the_nul(s: *const u8)
//@ req [?f]s[..3] |-> ?bs &*& bs == [104, 0, 105];
//@ ens [f]s[..3] |-> bs;
{
    let n = c_strlen(s); //~should_fail
}

// MUST FAIL: the result is the index of the nul, not the length with the nul.
unsafe fn off_by_one(s: *const u8)
//@ req [?f]s[..3] |-> ?bs &*& bs == [104, 105, 0];
//@ ens [f]s[..3] |-> bs;
{
    let n = c_strlen(s);
    //@ assert n == 3; //~should_fail
}

fn main() {}
