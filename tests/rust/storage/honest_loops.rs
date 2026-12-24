// Honest loops. The invariants say nothing about locals that are not alive at the loop's head.
#![allow(dead_code, unused_mut, unused_assignments)]
unsafe fn is_zero(x: &u8) -> bool
//@ req [?f](*x |-> ?v) &*& [?g]ref_initialized(x);
//@ ens [f](*x |-> v) &*& [g]ref_initialized(x) &*& result == (v == 0);
//@ on_unwind_ens false;
{
    *x == 0
}
unsafe fn h02(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    loop {
        //@ inv true;
        if n == 9 { break; }
        let mut s = n;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        if is_zero(&s) {
            //@ end_ref_readonly(sp);
            return 1;
        }
        //@ end_ref_readonly(sp);
        if n == 1 { continue; }
        if n == 2 { break; }
    }
    0
}
unsafe fn g_loop(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    loop {
        //@ inv true;
        let mut s = n;
        s = n;
        //@ let p = precreate_ref(&s);
        //@ init_ref_readonly(p, 1/2);
        let c = is_zero(&s);
        //@ end_ref_readonly(p);
        if c { break; }
        if n == 1 { continue; }
        if n == 2 { return 1; }
    }
    0
}
// A local that is alive at the head keeps its address and its value through the loop.
unsafe fn alive_at_head(n: u8) -> u8
//@ req true;
//@ ens result == 5;
//@ on_unwind_ens false;
{
    let mut k = 5u8;
    let p = &raw mut k;
    let mut i = 0u8;
    loop {
        //@ inv k |-> 5 &*& p == &k;
        if i >= n { break; }
        let mut s = i;
        let q = &raw mut s;
        *q = *p;
        i += 1;
    }
    *p
}
// The same local lives twice, and a pointer into each life is used within that life.
unsafe fn two_lives(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0u8;
    while i < n {
        //@ inv i < n;
        let mut s = i;
        let p = &raw mut s;
        *p = 3;
        let r = *p;
        //@ assert r == 3;
        i += 1;
    }
}
fn main() {}
