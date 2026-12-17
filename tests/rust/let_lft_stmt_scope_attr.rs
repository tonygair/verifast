// Review C1 (fix round, Part A): a statement-scoped `let_lft` before a statement with an attribute (`#[allow(..)] { .. }`).
// Before, the block was not seen as block-like, and the scope silently ran on to the next `;`. Refused with an ordinary error
// at the statement. (Run with a check of the reason.)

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
    #[allow(unused)]
    { nop(); }
    //@ end_lifetime(k);
}

fn main() {}
