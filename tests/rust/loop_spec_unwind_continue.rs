// This body always ends with `continue`, so VeriFast does not recognize it as the body of the loop and does not move the loop spec to the loop's
// head. Then the cleanup block that drops the iterator has an entry (after a panic in the iterator's `next`) that does not check the loop spec.
// This is refused. See loop_spec_unwind.rs.

unsafe fn step()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{}

unsafe fn always_continue(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
        step();
        continue;
    } //~should_fail
}

fn main() {}
