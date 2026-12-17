// verifast_options{ignore_unwind_paths}

// drop_explicit_spec.rs in a #![no_std] crate, where the impl is named `<WriteOnDrop as core::ops::Drop>::drop`.

#![no_std]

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

unsafe fn write_via_drop(p: *mut u8)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 42;
{
    {
        let mut g = WriteOnDrop { dst: p };
        g.dst = p;
        //@ close <WriteOnDrop>.own(t, g);
    }
}

unsafe fn write_via_drop_wrong_value(p: *mut u8)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 43; //~should_fail
{
    {
        let mut g = WriteOnDrop { dst: p };
        g.dst = p;
        //@ close <WriteOnDrop>.own(t, g);
    }
}
