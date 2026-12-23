#![feature(slice_internals)]
// Match guards. In a guard, rustc binds each variable of the pattern to a reference to the matched place (`_g = &P`), and the
// arm's own binding is made only after the guard holds. VeriFast translates such a reference as a copy of P's value, when it
// can check that nothing writes P before the reference is read (see find_guard_views in vf_mir_translator.ml). These are the
// uses that verify; the claims that are false are refused. match_guard_binding_refused.rs has the guards that are not supported.

// The payload of an Option, as in CStr::from_bytes_with_nul's `Some(nul_pos) if nul_pos + 1 == bytes.len()`.
unsafe fn is_some_n(o: Option<usize>, n: usize) -> bool
//@ req true;
//@ ens result == (o == std::option::Option::Some(n));
{
    match o {
        Some(p) if p == n => true,
        Some(_q) => false,
        None => false,
    }
}

// The guard failed: the next arm knows that.
unsafe fn next_arm_knows(o: Option<usize>, n: usize) -> usize
//@ req true;
//@ ens true;
{
    match o {
        Some(p) if p == n => 0,
        Some(q) => {
            //@ assert q != n;
            1
        }
        None => 2,
    }
}

// MUST FAIL: in the next arm, the guard did not hold.
unsafe fn next_arm_wrong(o: Option<usize>, n: usize) -> usize
//@ req true;
//@ ens true;
{
    match o {
        Some(p) if p == n => 0,
        Some(q) => {
            //@ assert q == n; //~should_fail
            1
        }
        None => 2,
    }
}

// MUST FAIL: a contract that says the guard's arm is taken when it is not.
unsafe fn wrong_contract(o: Option<usize>, n: usize) -> bool
//@ req true;
//@ ens result == (o != std::option::Option::None); //~should_fail
{
    match o {
        Some(p) if p == n => true,
        Some(_q) => false,
        None => false,
    }
}

// memchr's result, as in from_bytes_with_nul: the arm is taken iff the first nul is the last byte.
unsafe fn nul_is_last(s: &[u8]) -> bool
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
/*@
ens [f](s as *u8)[..s.len()] |-> bs &*&
    if result { 1 <= length(bs) &*& nth(length(bs) - 1, bs) == 0 &*& !mem(0, take(length(bs) - 1, bs)) } else { true };
@*/
{
    let nul_pos = core::slice::memchr::memchr(0, s);
    match nul_pos {
        Some(nul_pos) if nul_pos + 1 == s.len() => true,
        Some(_) => false,
        None => false,
    }
}

// MUST FAIL: the same with `!=`: the arm is taken for a nul that is not the last byte.
unsafe fn nul_is_last_wrong(s: &[u8]) -> bool
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
/*@
ens [f](s as *u8)[..s.len()] |-> bs &*&
    if result { 1 <= length(bs) &*& nth(length(bs) - 1, bs) == 0 } else { true }; //~should_fail
@*/
{
    let nul_pos = core::slice::memchr::memchr(0, s);
    match nul_pos {
        Some(nul_pos) if nul_pos + 1 != s.len() => true,
        Some(_) => false,
        None => false,
    }
}

// Two bindings of one pattern, each a copy of its place.
unsafe fn ordered(a: Option<u8>, b: Option<u8>) -> bool
//@ req true;
/*@
ens result == match a { Option::None => false, Option::Some(x) =>
    match b { Option::None => false, Option::Some(y) => x < y } };
@*/
{
    match (a, b) {
        (Some(x), Some(y)) if x < y => true,
        _ => false,
    }
}

// The whole scrutinee bound in a guard.
unsafe fn above_five(x: u8) -> bool
//@ req true;
//@ ens result == (x > 5);
{
    match x {
        y if y > 5 => true,
        _ => false,
    }
}

struct S { a: u8, b: u8 }

// A guard may write what it does not bind: s.b, not s.a.
unsafe fn writes_other_field(mut s: S) -> u8
//@ req true;
//@ ens result == if s.a > 0 { 1 } else { 0 };
{
    match s {
        S { a, .. } if { s.b = 1; a > 0 } => s.b,
        _ => 0,
    }
}

// A guard with an effect on memory that is not the scrutinee.
unsafe fn counts(o: Option<u8>, c: *mut u32)
//@ req *c |-> ?v &*& v < 100;
//@ ens *c |-> if o == std::option::Option::None { v } else { v + 1 };
{
    match o {
        Some(p) if { *c += 1; p > 7 } => {}
        _ => {}
    }
}

// An or-pattern: the binding is borrowed at two places.
unsafe fn either(a: Option<u8>, b: Option<u8>) -> u8
//@ req true;
//@ ens true;
{
    match (a, b) {
        (Some(x), _) | (None, Some(x)) if x > 3 => {
            //@ assert x > 3;
            x
        }
        _ => 0,
    }
}

// In a loop.
unsafe fn count_matches(n: u8) -> u8
//@ req true;
//@ ens result <= n;
{
    let mut i = 0;
    let mut k = 0;
    loop {
        //@ inv i <= n &*& k <= i;
        if i == n { break; }
        let o = if i % 2 == 0 { Some(i) } else { None };
        match o {
            Some(p) if p > 0 => k += 1,
            _ => {}
        }
        i += 1;
    }
    k
}

fn main() {}
