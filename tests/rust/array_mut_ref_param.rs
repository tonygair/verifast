// A safe function with a `&mut [T; N]` parameter. Its generated contract says what the reference owns: the array value it points
// to and `<[T; N]>.own` of that value (Array_own in bin/rust/prelude_core.rsspec: each element owned). Before, generating the
// contract crashed ("Pattern matching failed" in add_in_out_param_asns): the translator had no ownership for array types.

fn const_len<const N: usize>(a: &mut [char; N])
//@ req true;
//@ ens true;
{
}

fn fixed_len(a: &mut [u8; 3])
//@ req true;
//@ ens true;
{
}

// The same, with the ownership spelled out by the user.
fn spelled_out<const N: usize>(a: &mut [char; N])
//@ req thread_token(?t) &*& *a |-> ?v &*& <[char; N]>.own(t, v);
//@ ens thread_token(t) &*& *a |-> ?v1 &*& <[char; N]>.own(t, v1);
//@ on_unwind_ens false;
{
}

// The ownership is really asked for at the end: a body that gives it away is refused (by the check of the user's contract
// against the generated one).
fn leaks<const N: usize>(a: &mut [char; N]) //~should_fail
//@ req thread_token(?t) &*& *a |-> ?v &*& <[char; N]>.own(t, v);
//@ ens thread_token(t) &*& *a |-> v;
//@ on_unwind_ens false;
{
    //@ leak <[char; N]>.own(t, v);
}

fn main() {}
