// Each function reads or writes the memory of a local that has ended. Each must be refused at the marked line.
#![allow(dead_code, unused_mut, unused_assignments)]
unsafe fn b_raw() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let p: *mut u8;
    {
        let mut s = 7u8;
        p = &raw mut s;
    }
    *p //~should_fail
}
unsafe fn b_read_after() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let p: *const u8;
    {
        let mut s = 7u8;
        s = 8;
        //@ let sp = precreate_ref(&s);
        //@ init_ref_readonly(sp, 1/2);
        p = &s as *const u8;
        //@ end_ref_readonly(sp);
    }
    *p //~should_fail
}
// The pointer is into the previous round's local.
unsafe fn loop_fresh()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut old: *mut u64 = 8 as *mut u64;
    let mut i = 0;
    loop {
        //@ inv (if i == 0 { true } else { old == &a }) &*& 0 <= i &*& i <= 1;
        let mut a: u64 = 1;
        if i == 1 {
            *old = 9; //~should_fail
            break;
        }
        old = &raw mut a;
        i = i + 1;
    }
}
unsafe fn loop_fresh_no_claim()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut old: *mut u64 = 8 as *mut u64;
    let mut i = 0;
    loop {
        //@ inv 0 <= i &*& i <= 1;
        let mut a: u64 = 1;
        if i == 1 {
            *old = 9; //~should_fail
            break;
        }
        old = &raw mut a;
        i = i + 1;
    }
}
// The loop is left by break while s is alive in its body.
unsafe fn after_break() -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut p: *mut u8 = 8 as *mut u8;
    loop {
        //@ inv true;
        let mut s = 7u8;
        p = &raw mut s;
        break;
    }
    *p //~should_fail
}
// The same with a loop spec.
unsafe fn after_break_spec(n: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut p: *mut u8 = 8 as *mut u8;
    loop {
        /*@
        req true;
        ens *p |-> 7; //~should_fail
        @*/
        let mut s = 7u8;
        p = &raw mut s;
        if n == 0 { break; }
    }
    *p
}
// The memory is given away inside the block, and is missing when the block ends.
unsafe fn eat(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ leak *p |-> v;
}
unsafe fn given_away()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    {
        let mut s = 7u8;
        eat(&raw mut s);
    }
    let z = 1u8; //~should_fail
}
fn main() {}
