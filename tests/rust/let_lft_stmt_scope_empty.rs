// Fix round, Part A: a statement-scoped `let_lft` that no statement follows (the block ends first). Its scope would be empty.
// Refused with an ordinary error at the `let_lft`. (Run with a check of the reason.)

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
    {
        nop();
        //@ let_lft 'k = k;
    }
    //@ end_lifetime(k);
}

fn main() {}
