// verifast_options{ignore_unwind_paths}

// Ch10: the counterpart of drop_field_no_glue.rs. A field WITH drop glue (`Vec<u8>`) is dropped after `Drop::drop`
// returns, so `drop` must still hand back its ownership. This `drop` keeps it, and VeriFast refuses.

pub struct Holder {
    v: Vec<u8>, //~should_fail
    n: usize,
}

impl Drop for Holder {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& Holder_full_borrow_content(t, self)();
    //@ ens thread_token(t) &*& (*self).v |-> ?_ &*& (*self).n |-> ?_ &*& struct_Holder_padding(self);
    {
        //@ open Holder_full_borrow_content(t, self)();
        //@ open_points_to(self);
        //@ open Holder_own(t, ?h);
        //@ leak <std::vec::Vec<u8, std::alloc::Global>>.own(t, h.v);
    }
}

fn main() {}
