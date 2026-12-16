// Attack 7 of the Part A plan: a `let_lft` inside a call argument is not at statement position. Its tag is the
// statement tag, which rustc refuses there: a static error, never a mis-scoped lifetime. (Run with `!verifast`.)

unsafe fn id(x: u8) -> u8
//@ req true;
//@ ens result == x;
{
    x
}

unsafe fn f() -> u8
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    let r = id(/*@ let_lft 'k = k; @*/ 3);
    //@ end_lifetime(k);
    r
}

fn main() {}
