// T5, Approved 2026-12-15. An `on_unwind` block for each kind of site: a call, an `assert!`, a division-by-zero check (MIR `Assert`) and a drop. Each S closes `done(s)`, which the fn's `on_unwind_ens` asks for: S runs before `on_unwind_ens` is checked, and only on the
// path after the panic of its own site. Run both ways.

//@ pred done(s: i32) = true;

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

unsafe fn at_call(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t) &*& done(1);
{
    //@ on_unwind { close done(1); }
    let r = may_panic(n);
    r
}

unsafe fn at_assert(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t) &*& done(2);
{
    //@ on_unwind { close done(2); }
    assert!(n != 7);
}

unsafe fn at_division_check(n: u64, d: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t) &*& done(4);
{
    //@ on_unwind { close done(4); }
    let x = n / d;
    x
}

// A guard whose drop can panic (as in drop_contract_unwind.rs). Then the place holds 8.

struct Loud { p: *mut i32 }

//@ pred <Loud>.own(t, g) = *g.p |-> _;

unsafe fn set_loudly(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 7;
//@ on_unwind_ens *p |-> 8;
{
    *p = 7;
}

impl Drop for Loud {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Loud_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Loud_padding(self) &*& *g.p |-> 8;
    //@ safety_proof { open <Loud>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { set_loudly(self.p); }
    }
}

// The drop of `g` at the end of its block.
unsafe fn at_drop(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8 &*& done(7);
{
    {
        let g = Loud { p };
        //@ on_unwind { close done(7); }
    }
}

// Two sites, each with its own block: on each path after a panic, only the S of that site runs.
unsafe fn two_sites(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t) &*& done(?s) &*& s == 5 || s == 6;
{
    //@ on_unwind { close done(5); }
    let a = may_panic(n);
    //@ on_unwind { close done(6); }
    let b = may_panic(a);
    b
}

fn main() {}
