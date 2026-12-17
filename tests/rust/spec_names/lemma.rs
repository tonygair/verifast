// A lemma cannot have the name of a lemma of a spec file either (G248).
/*@

lem end_ref_readonly<T>(p: *T) //~should_fail
    req true;
    ens true;
{}

@*/

fn main() {}
