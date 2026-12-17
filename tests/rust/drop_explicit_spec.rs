// verifast_options{ignore_unwind_paths}

// A struct of this crate with a Drop impl and no field that needs drop is dropped, at the crate's own drop sites,
// by a call of its `drop` verified against the impl's explicit spec. Here the caller sees the write that the drop
// does through a raw pointer. The explicit precondition must follow from `*self |-> v &*& own(v)` (what generic
// drop sites hold; see drop_explicit_spec_pre.rs); extra postcondition chunks are lost at generic drop sites.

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

struct ClaimsTooMuch { dst: *mut u8 }

/*@
pred <ClaimsTooMuch>.own(t, v) = *v.dst |-> _;
@*/

impl Drop for ClaimsTooMuch {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <ClaimsTooMuch>.own(t, v);
    //@ ens thread_token(t) &*& (*self).dst |-> v.dst &*& struct_ClaimsTooMuch_padding(self) &*& *v.dst |-> 43; //~should_fail
    {
        //@ open <ClaimsTooMuch>.own(t, v);
        //@ open_points_to(self);
        unsafe { *self.dst = 42; }
    }
}

fn main() {}
