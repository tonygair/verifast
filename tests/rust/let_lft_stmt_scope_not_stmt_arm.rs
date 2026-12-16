// Attack 7 of the Part A plan: a `let_lft` before the expression of a match arm is not at statement position. Its tag
// is the statement tag, which rustc refuses there: a static error, never a mis-scoped lifetime. (Run with `!verifast`.)

unsafe fn id(x: u8) -> u8
//@ req true;
//@ ens result == x;
{
    x
}

unsafe fn f(b: bool) -> u8
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    let r = match b {
        true => /*@ let_lft 'k = k; @*/ id(3),
        false => 4,
    };
    //@ end_lifetime(k);
    r
}

fn main() {}
