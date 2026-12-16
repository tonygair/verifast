// Attack 12c of the Part B plan: a binder `|x|` on a ghost command that does not follow an expression (here, a
// statement) has no value to bind: the translator refuses it, a static error. (Run with `!verifast`.)

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn f()
//@ req true;
//@ ens true;
{
    nop();
    /*@ |i| assert true; @*/
    nop();
}

fn main() {}
