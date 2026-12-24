// A panic in a pass of a requires/ensures loop while a local of that pass lives (found by the attack on local-outlives, e01/e02).
// The path after the panic leaves the loop with the loop entry's environment, where that local has no storage; its memory is
// taken when the panic leaves the pass, so the loop's on_unwind_ens cannot hand it on. Run with the paths after a panic.
#![allow(dead_code, unused_mut, unused_assignments, unused_variables)]

unsafe fn may_panic(b: bool)
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    if b { panic!("x"); }
}

// Must fail: the function's on_unwind_ens would give the caller the memory of s, which is gone when f returns.
unsafe fn round_local(pp: *mut *const u8, n: u8)
//@ req *pp |-> _;
//@ ens *pp |-> _;
//@ on_unwind_ens *pp |-> ?q &*& *q |-> 5;
{
    let mut i = 0u8;
    loop {
        /*@
        req *pp |-> _;
        ens *pp |-> _;
        on_unwind_ens *pp |-> ?q &*& *q |-> 5; //~should_fail
        @*/
        if i >= n { break; }
        let mut s = 5u8;
        *pp = &raw const s;
        may_panic(true);
        i += 1;
    }
}

// Must fail: the same, the local in a block of the pass.
unsafe fn round_block_local(pp: *mut *const u8, n: u8)
//@ req *pp |-> _;
//@ ens *pp |-> _;
//@ on_unwind_ens *pp |-> ?q &*& *q |-> 5;
{
    let mut i = 0u8;
    loop {
        /*@
        req *pp |-> _;
        ens *pp |-> _;
        on_unwind_ens *pp |-> ?q &*& *q |-> 5; //~should_fail
        @*/
        if i >= n { break; }
        { let mut s = 5u8; *pp = &raw const s; may_panic(i == 3); }
        i += 1;
    }
}

// Must pass: the pass's local is not claimed after the panic.
unsafe fn round_local_ok(pp: *mut *const u8, n: u8)
//@ req *pp |-> _;
//@ ens *pp |-> _;
//@ on_unwind_ens *pp |-> _;
{
    let mut i = 0u8;
    loop {
        /*@
        req *pp |-> _;
        ens *pp |-> _;
        on_unwind_ens *pp |-> _;
        @*/
        if i >= n { break; }
        let mut s = 5u8;
        *pp = &raw const s;
        may_panic(i == 3);
        i += 1;
    }
}

fn main() {}
