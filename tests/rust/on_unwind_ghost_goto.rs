// Attack 18 of the Part C plan: there is no ghost `goto` in Rust ghost code, so an on_unwind cannot jump to the normal
// path that way: a parse error. (Run with `!verifast`.)

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

unsafe fn g()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    may_panic_plain() /*@ on_unwind { goto x; } @*/;
}

fn main() {}
