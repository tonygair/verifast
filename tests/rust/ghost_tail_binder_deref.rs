// Attack B03 (fix round, Part B): a binder `|x|` after a dereference. `*p /*@ |x| .. @*/` becomes
// `*p.VeriFast_ghost_tail_n()`, so x would be the pointer p, not the value it points to (before, `assert x == p` verified).
// Refused by rewrite_check. (Run with a check of the reason.)

unsafe fn f(p: *mut i32) -> i32
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    let r = *p /*@ |x| assert x == p; @*/;
    r
}

fn main() {}
