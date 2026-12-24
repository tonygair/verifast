// A ghost command in the length of an array `[x; ..]` is not part of the fn's body, so VeriFast never ran it: even
// `assert false` there passed. It is refused.
fn g() -> usize
//@ req true;
//@ ens true;
{
    let a = [0u8; { /*@ assert true; @*/ //~should_fail
        3 }];
    a.len()
}

fn main() { let _ = g(); }
