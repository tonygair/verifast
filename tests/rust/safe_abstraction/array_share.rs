// The shared ownership of an array `[T; N]` at `l` is `<[T; N]>.share` (Array_share): the validity of the address
// (slice_ptr_valid) and the shared ownership of each element (`array_share::<T>(k, t, l as *T, N)`), so a safe function
// can take `&[T; N]`.

pub fn len<'b>(cs: &'b [char; 2]) -> usize {
    2
}

unsafe fn call_len<'a>(cs: *const [char; 2]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_](<[char; 2]>.share('a, t, cs));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len/*@::<'a>@*/(&*cs);
    r
}

// The elements' shares alone are not enough: the address must be valid too.
unsafe fn call_len_elems_only<'a>(cs: *const [char; 2]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_]array_share::<char>('a, t, cs as *char, 2);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len/*@::<'a>@*/(&*cs); //~should_fail
    r
}

// With the validity of the address given separately, the caller can close the array's share.
unsafe fn call_len_closed<'a>(cs: *const [char; 2]) -> usize
/*@
req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_]array_share::<char>('a, t, cs as *char, 2) &*&
    slice_ptr_valid::<char>(cs as *char, 2) == true;
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ assert [?f]array_share::<char>('a, t, cs as *char, 2);
    //@ close [f]Array_share::<char, 2>()('a, t, cs);
    let r = len/*@::<'a>@*/(&*cs);
    r
}

// The caller must supply the elements' shared ownership.
unsafe fn call_len_without_share<'a>(cs: *const [char; 2]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len/*@::<'a>@*/(&*cs); //~should_fail
    r
}

// The share is per element: one element's share does not cover two.
unsafe fn call_len_short_share<'a>(cs: *const [char; 2]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_]array_share::<char>('a, t, cs as *char, 1);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len/*@::<'a>@*/(&*cs); //~should_fail
    r
}

// A const generic length: the share covers `int_of_const(typeid(N))` elements.
pub fn len_n<'b, const N: usize>(cs: &'b [char; N]) -> usize {
    0
}

unsafe fn call_len_n<'a, const N: usize>(cs: *const [char; N]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_](<[char; N]>.share('a, t, cs));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len_n/*@::<N, 'a>@*/(&*cs);
    r
}

unsafe fn call_len_n_short<'a, const N: usize>(cs: *const [char; N]) -> usize
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_]array_share::<char>('a, t, cs as *char, int_of_const(typeid(N)) - 1);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let r = len_n/*@::<N, 'a>@*/(&*cs); //~should_fail
    r
}
