// Fix round, Part B: with the operator's expression in parentheses, a binder `|x|` names the value of the whole expression,
// and the ghost command always runs. The forms that rewrite_check refuses without parentheses (ghost_tail_binder_operand.rs,
// _and.rs, _deref.rs) verify here, and the should_fail lines show that x is the whole value.
// Run with -ignore_unwind_paths -allow_should_fail -allow_dead_code.

unsafe fn g() -> bool
//@ req true;
//@ ens result == true;
{
    true
}

unsafe fn neg(a: i32) -> i32
//@ req a == 5;
//@ ens result == -5;
{
    let r = (-a) /*@ |x| assert x == -5; @*/;
    r
}

unsafe fn neg_bad(a: i32) -> i32
//@ req a == 5;
//@ ens true;
{
    let r = (-a) /*@ |x| assert x == 5; @*/; //~should_fail
    r
}

unsafe fn and(c: bool) -> bool
//@ req c == false;
//@ ens true;
{
    let r = (c && g()) /*@ |x| assert x == false; @*/;
    r
}

unsafe fn and_runs(c: bool) -> bool
//@ req c == false;
//@ ens true;
{
    let r = (c && g()) /*@ |x| assert false; @*/; //~should_fail
    r
}

unsafe fn deref(p: *mut i32) -> i32
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    let r = (*p) /*@ |x| assert x == v; @*/;
    r
}

fn main() {}
