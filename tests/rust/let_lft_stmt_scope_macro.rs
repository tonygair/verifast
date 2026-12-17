// Attack A01 (fix round, Part A): a statement-scoped `let_lft` before a macro call with braces, `m! { .. }`. Such a statement
// ends at its `}` without a `;`, which VeriFast cannot tell from the tokens (before, the scope silently ran on over the next
// statement). Refused with an ordinary error at the statement. (Run with a check of the reason.)

macro_rules! m { () => { nop() } }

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
    m!{}
    needs_token/*@::<'k>@*/();
    //@ end_lifetime(k);
}

fn main() {}
