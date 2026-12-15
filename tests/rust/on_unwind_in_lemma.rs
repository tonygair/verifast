// T5, Approved 2026-12-15. Refused: an `on_unwind` block in the body of a lemma (other ghost code). Run both ways.

/*@

lem l()
    req true;
    ens true;
{
    on_unwind { } // refused here, by the parser (a parse error, so the run list expects this file to fail: !verifast)
}

@*/

fn main() {}
