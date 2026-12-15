// T5, Approved 2026-12-15. Refused: an `on_unwind` block in a safety proof (other ghost code), also around T3's `call()` match. Run both ways.

pub fn f(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    on_unwind { } // refused here, by the parser (a parse error, so the run list expects this file to fail: !verifast)
    let o = call();
    match o {
        returning(r) => { }
        unwinding => { }
    }
}
@*/
{
    if n == 7 { panic!(); }
    n
}

fn main() {}
