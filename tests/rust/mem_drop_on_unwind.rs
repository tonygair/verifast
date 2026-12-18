// Ch10 G1 (see mem_drop_local_drop.rs): a `mem::drop` call with an `on_unwind { .. }` block after it stays a call, so the
// block has its call (before, the exporter stopped: "on_unwind is not directly after a call"). Unwind paths are checked.

#![allow(dead_code)]

pub struct Cell0 { v: u8 }

/*@
pred <G>.own(t, g) = (*g.p).v |-> ?_;
@*/

pub struct G { p: *mut Cell0 }

impl Drop for G {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <G>.own(t, v);
    //@ ens thread_token(t) &*& (*self).p |-> v.p &*& struct_G_padding(self) &*& (*v.p).v |-> 7;
    //@ on_unwind_ens false;
    {
        //@ open <G>.own(t, v);
        //@ open_points_to(self);
        unsafe { (*self.p).v = 7; }
    }
}

// As a call, `mem::drop` only consumes `.own`; its unwind path runs the block.
unsafe fn with_on_unwind(c: *mut Cell0)
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g = G { p: c };
    //@ close <G>.own(t, g);
    std::mem::drop(g) /*@ on_unwind { assert true; } @*/;
}

// ---- Should fail ----

// The call does not show the drop's write.
unsafe fn with_on_unwind_sees_nothing(c: *mut Cell0)
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    let g = G { p: c };
    //@ close <G>.own(t, g);
    std::mem::drop(g) /*@ on_unwind { assert true; } @*/;
}

fn main() {}
