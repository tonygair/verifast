// T5, Approved 2026-12-15. Refused: an `on_unwind` block with no call, assert! or drop that may unwind on the next line. Run both ways.

fn f(n: u64) -> u64
//@ req true;
//@ ens true;
{
    //@ on_unwind { } //~should_fail
    let m = n;
    m
}

fn main() {}
