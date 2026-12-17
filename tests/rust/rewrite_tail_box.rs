// SOUNDNESS (G417): the ghost command after `*b` is tagged as `*b.VeriFast_ghost_tail_0()`. That would move b, and drop the Box at the end of the inner
// block. In the program, b lives until the end of the fn.

unsafe fn box_gone(mut b: Box<u8>)
//@ req thread_token(?t) &*& std::boxed::Box_in::<u8, std::alloc::Global>(t, b, ?alloc_id, ?v);
//@ ens thread_token(t);
{
    {
        let r = &raw mut *b //~should_fail
        /*@ {
            assert points_to::<std::boxed::Box<u8, std::alloc::Global>>(?q, b);
            std::boxed::Box_separate_contents::<u8, std::alloc::Global>(q);
            close exists(q);
        } @*/;
        //@ open exists(?q);
        //@ std::boxed::Box_unseparate_contents::<u8, std::alloc::Global>(q);
        //@ assert std::boxed::Box_in::<u8, std::alloc::Global>(t, ?b1, alloc_id, v);
        //@ close u8_own(t, v);
        //@ std::boxed::Box_in_to_own::<u8, std::alloc::Global>(b1);
    }
}

fn main() {}
