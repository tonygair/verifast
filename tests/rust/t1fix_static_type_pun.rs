// Approved 2026-12-15 (T1 fix). A pointer to an immutable static at a type that is not the static's own type gets no value: the read is refused.
// From the T1a attack (t1-attack-20261215): A06, A07, A08, A10, A11, A24b; the prototype accepted all of them, with 0 errors.
// Each `//~should_fail` line must be refused (with the fix, at the read, because the reference carries no points-to). The reads
// of the same statics at their own types (the `own_type_*` fns) must still get the value.

// A06/A11: [u32; 1] seen as [u8; 4]. The prototype assumed size_of::<u8>() == 4 (the static's stride), so anything followed.
static S6: [u32; 1] = [0x01020304];
const C6: &[u8; 4] = unsafe { &*(&S6 as *const [u32; 1] as *const [u8; 4]) };

// A07: a tuple (u8, u8) seen as [u8; 2]. The prototype assumed size_of::<u8>() == 0 (a tuple has no stride).
static S7: (u8, u8) = (1, 2);
const C7: &[u8; 2] = unsafe { &*(&S7 as *const (u8, u8) as *const [u8; 2]) };

// A08: [u16; 2] = [1, 2] (bytes 01 00 02 00) seen as (u8, u8): the real value is (1, 0); the prototype believed (1, 2).
static S8: [u16; 2] = [1, 2];
const C8: &(u8, u8) = unsafe { &*(&S8 as *const [u16; 2] as *const (u8, u8)) };

// A24b: no unsafe code at all: std::array::from_ref (a safe const fn) gives a `&[(u8, u8); 1]` at offset 0 of a (u8, u8) static.
static S24: (u8, u8) = (1, 2);
const C24: &[(u8, u8); 1] = std::array::from_ref(&S24);

unsafe fn a06_false_value() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 99;
{
    C6[0] //~should_fail
}

unsafe fn a11_vacuous()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = C6[0]; //~should_fail
    //@ assert false;
}

unsafe fn a07_false_value() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 99;
{
    C7[0] //~should_fail
}

unsafe fn a10b_vacuous()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = C7[0]; //~should_fail
    //@ assert false;
}

unsafe fn a08_false_value() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2;
{
    C8.1 //~should_fail
}

unsafe fn a10d_vacuous()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = C8.1; //~should_fail
    //@ assert false;
}

unsafe fn a24b_vacuous()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = C24[0].0; //~should_fail
    //@ assert false;
}

// Controls: the same statics, read at their own types, get their values; and those values do not make the path infeasible.

unsafe fn own_type_array() -> u32
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 0x01020304;
{
    S6[0]
}

unsafe fn own_type_tuple() -> u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2;
{
    S7.1
}

unsafe fn own_type_array_u16() -> u16
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2;
{
    S8[1]
}

unsafe fn own_type_false() -> u16
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 1; //~should_fail
{
    S8[1]
}

unsafe fn own_type_not_vacuous()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let x = S24.1;
    //@ assert false; //~should_fail
}
