// Attack A11 / review C3 (fix round, Part A): a `let_lft` in the middle of a statement, after the `}` of a struct literal.
// Before, it was taken for a statement-scoped `let_lft` with a ghost-tail tag, and the translator crashed (Not_found in
// find_blocks). Refused with an ordinary error at the `let_lft`. (Run with a check of the reason.)

pub struct S { a: u8 }

impl S {
    unsafe fn get(self) -> u8
    //@ req true;
    //@ ens result == self.a;
    {
        self.a
    }
}

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn f() -> u8
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    let v = S { a: 1 } /*@ let_lft 'k = k; @*/ .get();
    //@ end_lifetime(k);
    v
}

fn main() {}
