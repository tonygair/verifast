// Attack A03 (fix round, Part A): a statement-scoped `let_lft` before an item (a nested fn). An item is not run, and it ends
// at its `}` without a `;` (before, the scope silently ran on over the next statement). Refused with an ordinary error at the
// item. (Run with a check of the reason.)

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn needs_token<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
}

unsafe fn f()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    fn inner() {}
    needs_token/*@::<'k>@*/();
    //@ end_lifetime(k);
}

fn main() {}
