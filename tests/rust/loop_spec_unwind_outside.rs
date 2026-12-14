// The guard in the head of the `for` loop is dropped by one cleanup block after a panic in `bound`, which runs before the loop, and after one in
// the loop. That block is at the closing brace of the loop's body, so VeriFast takes it for code of the loop, with an entry that does not check
// the loop spec. This is refused. See loop_spec_unwind.rs.

struct Guard { n: usize }

impl Drop for Guard {
    fn drop<'a>(&'a mut self) {}
}

unsafe fn guard() -> Guard
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    Guard { n: 5 }
}

impl Guard {

    unsafe fn bound<'a>(&'a self) -> usize
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens true;
    {
        3
    }

}

unsafe fn step()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{}

unsafe fn shared_with_code_before_loop()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    for _i in 0..guard().bound() {
        /*@
        req thread_token(t) &*& iter |-> _;
        ens thread_token(t) &*& iter |-> _;
        @*/
        step();
    } //~should_fail
}

fn main() {}
