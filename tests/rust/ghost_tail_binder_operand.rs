// Attack B01 (fix round, Part B): a binder `|x|` after the operand of a unary operator. `-a /*@ |x| .. @*/` becomes
// `-a.VeriFast_ghost_tail_n()`, so x would be a, not -a (before, this verified with x == a). rewrite_check refuses a binder
// whose tag is directly under an operator, with a message that says to put the expression in parentheses. (Run with a check
// of the reason.) The same form in parentheses verifies: see ghost_tail_binder_parens.rs.

unsafe fn f(a: i32) -> i32
//@ req a == 5;
//@ ens result == -5;
{
    let r = -a /*@ |x| assert x == 5; @*/;
    r
}

fn main() {}
