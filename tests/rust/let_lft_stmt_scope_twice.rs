// A statement-scoped `let_lft` must be followed by its statement, not by another ghost command (here a second
// `let_lft`, whose scope would be ambiguous): a hard error from the preprocessor. (Run with `!verifast`.)

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn f()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'a = k;
    //@ let_lft 'b = k;
    nop();
    //@ end_lifetime(k);
}

fn main() {}
