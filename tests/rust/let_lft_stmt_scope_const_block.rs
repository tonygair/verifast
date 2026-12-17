// Review C1 (fix round, Part A): a statement-scoped `let_lft` before a `const { .. }` block statement, which ends at its `}`
// without a `;`. Refused with an ordinary error at the statement. (Run with a check of the reason.)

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
    //@ let_lft 'k = k;
    const { assert!(true) }
    //@ end_lifetime(k);
}

fn main() {}
