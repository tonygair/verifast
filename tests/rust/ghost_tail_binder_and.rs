// Attack B02 (fix round, Part B): a binder `|x|` after the right operand of `&&`. `c && g() /*@ |x| S @*/` becomes
// `c && g().VeriFast_ghost_tail_n()`: x would be g()'s value, and S would run only when c is true (before, `assert false`
// there verified when c was false). Refused by rewrite_check. (Run with a check of the reason.)
// (Without a binder, `c && g() /*@ S @*/;` is as before this change: S runs only when g() is called.)

unsafe fn g() -> bool
//@ req true;
//@ ens true;
{
    true
}

unsafe fn f(c: bool) -> bool
//@ req c == false;
//@ ens true;
{
    let r = c && g() /*@ |x| assert false; @*/;
    r
}

fn main() {}
