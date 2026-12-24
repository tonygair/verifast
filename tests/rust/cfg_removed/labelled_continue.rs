// As labelled_jump.rs, with `continue 'label`.
fn g()
//@ req true;
//@ ens true;
{
    let mut i: u8 = 0;
    'a: loop {
        //@ inv true;
        if i == 0 {
            i = 1;
            continue 'a /*@ assert true; @*/; //~should_fail
        }
        break;
    }
}

fn main() { g(); }
