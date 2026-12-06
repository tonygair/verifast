// verifast_options{ignore_unwind_paths}

// A field whose type has no drop glue (rustc's `needs_drop` is false) needs no ownership in a struct's `_drop`
// obligation, also if the type is not one VeriFast knows: here a std type that the prelude declares opaque and a
// crate struct that contains one. So neither struct below gets a `_drop` obligation.

pub struct Inner<'a, T> {
    it: std::slice::Iter<'a, T>,
    n: usize,
}

pub struct Outer {
    inner: Inner<'static, u8>,
}

/*@

pred <Outer>.own(t, s) = true;

lem Outer_send(t1: thread_id_t)
    req Outer_own(?t0, ?v);
    ens Outer_own(t1, v);
{
    open Outer_own(t0, v);
    close Outer_own(t1, v);
}

@*/

fn main() {}
