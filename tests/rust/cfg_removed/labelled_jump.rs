// A ghost command right after `break 'label` was taken to be that of the label, after the jump, so VeriFast never ran
// it: even `assert false` there passed. It is refused.
fn f()
//@ req true;
//@ ens true;
{
    'a: loop {
        break 'a /*@ assert true; @*/; //~should_fail
    }
}

fn main() { f(); }
