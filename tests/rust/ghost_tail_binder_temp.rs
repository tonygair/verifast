// Attack 10 of the Part B plan: a mid-chain ghost command after an expression that borrows a temporary
// (`(&mk()) /*@ |x| .. @*/ .len()`) is refused by rewrite_check (TEMPORARY_BORROWED). (Run with `!verifast`.)

unsafe fn mk() -> [u8; 2]
//@ req true;
//@ ens true;
{
    [1, 2]
}

unsafe fn f() -> usize
//@ req true;
//@ ens true;
{
    (&mk()) /*@ |x| assert true; @*/ .len()
}

fn main() {}
