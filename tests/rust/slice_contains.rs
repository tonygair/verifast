// `<[T]>::contains` (bin/rust/std/lib.rsspec). Its contract is only the safety contract of a safe function with two shared
// references: it says nothing about the result, and it may panic (it calls `T::eq`, which is user code for a general `T`).
// The callers are unsafe fns with spelled-out contracts: besides the shares that `contains` asks for, they give what the
// implicit reborrows of the two references ask for (`frac_borrow(k, ref_initialized_(..))`).

// The call verifies; the lifetime token comes back on the normal path and on the path where `contains` panics.
unsafe fn has<'a, T: PartialEq>(s: &'a [T], x: &'a T) -> bool
/*@
req thread_token(?t) &*& [_](<[T]>.share('a, t, s)) &*& [_](<T>.share('a, t, x)) &*&
    [_]frac_borrow('a, ref_initialized_(x)) &*& [?q]lifetime_token('a);
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    s.contains(x)
}

// The same for `char`, the element type of Challenge 20.
unsafe fn has_char<'a>(s: &'a [char], c: &'a char) -> bool
/*@
req thread_token(?t) &*& [_](<[char]>.share('a, t, s)) &*& [_](<char>.share('a, t, c)) &*&
    [_]frac_borrow('a, ref_initialized_(c)) &*& [?q]lifetime_token('a);
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    s.contains(c)
}

// Nothing is known about the result.
unsafe fn result_unknown<'a>(s: &'a [char], c: &'a char) -> bool
/*@
req thread_token(?t) &*& [_](<[char]>.share('a, t, s)) &*& [_](<char>.share('a, t, c)) &*&
    [_]frac_borrow('a, ref_initialized_(c)) &*& [?q]lifetime_token('a);
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == true; //~should_fail
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    s.contains(c)
}

// It may panic: a caller that claims not to panic is refused.
unsafe fn cannot_panic<'a, T: PartialEq>(s: &'a [T], x: &'a T) -> bool
/*@
req thread_token(?t) &*& [_](<[T]>.share('a, t, s)) &*& [_](<T>.share('a, t, x)) &*&
    [_]frac_borrow('a, ref_initialized_(x)) &*& [?q]lifetime_token('a);
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens false; //~should_fail
{
    s.contains(x)
}

// The slice must be shared: a caller without a share of it is refused.
unsafe fn no_slice_share<'a, T: PartialEq>(s: &'a [T], x: &'a T) -> bool
//@ req thread_token(?t) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    s.contains(x) //~should_fail
}

// So must the value looked for.
unsafe fn no_value_share<'a, T: PartialEq>(s: &'a [T], x: &'a T) -> bool
//@ req thread_token(?t) &*& [_](<[T]>.share('a, t, s)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    s.contains(x) //~should_fail
}

fn main() {}
