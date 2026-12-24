// A ghost command in an inline `const { .. }` block is not part of the fn's body, so VeriFast never ran it: even
// `assert false` there passed. It is refused.
fn f() -> usize
//@ req true;
//@ ens true;
{
    let b = const { /*@ assert true; @*/ //~should_fail
        4 };
    b
}

fn main() { let _ = f(); }
