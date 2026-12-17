// SOUNDNESS (G417): in `let x = (&mut mk(p), 0);`, the result of `mk` is dropped at the end of the block. With a tag for a ghost command, as in
// `(&mut mk(p), 0).VeriFast_ghost_tail_0()`, it would be dropped at the end of the `let`.

struct WriteOnDrop { dst: *mut u8 }

/*@
pred <WriteOnDrop>.own(t, v) = *v.dst |-> _;
@*/

impl Drop for WriteOnDrop {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <WriteOnDrop>.own(t, v);
    //@ ens thread_token(t) &*& (*self).dst |-> v.dst &*& struct_WriteOnDrop_padding(self) &*& *v.dst |-> 42;
    {
        //@ open <WriteOnDrop>.own(t, v);
        //@ open_points_to(self);
        unsafe { *self.dst = 42; }
    }
}

unsafe fn mk(p: *mut u8) -> WriteOnDrop
//@ req thread_token(?t) &*& *p |-> ?v;
//@ ens thread_token(t) &*& *p |-> v &*& result.dst == p;
{
    WriteOnDrop { dst: p }
}

// It returns 0.
unsafe fn go(p: *mut u8) -> u8
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _ &*& result == 42;
{
    *p = 0;
    let _x = (&mut mk(p), 0u8) /*@ close <WriteOnDrop>.own(t, WriteOnDrop { dst: p }); @*/; //~should_fail
    *p
}

fn main() {}
