// verifast_options{ignore_unwind_paths}

// Ch10 (String::drain): after `Drop::drop`, the compiler runs only the fields' drop glue. A field without drop glue
// (rustc's `needs_drop` is false), such as a `str::Chars<'a>`, is never used again, so a `drop` with a contract of its
// own need not hand back its ownership; only its points-to. (A `drop` without a contract keeps the full template.)
// drop_field_glue_fail.rs shows a field with drop glue still needs its ownership.

pub struct Holder<'a> {
    chars: core::str::Chars<'a>,
    n: usize,
}

/*@

pred<'a> <Holder<'a>>.own(t, h) = true;

lem Holder_own_mono<'a0, 'a1>()
    req Holder_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Holder_own::<'a1>(t, Holder::<'a1> { chars: upcast(v.chars), n: upcast(v.n) });
{
    open Holder_own::<'a0>(t, v);
    close Holder_own::<'a1>(t, Holder::<'a1> { chars: upcast(v.chars), n: upcast(v.n) });
}

@*/

impl<'a> Drop for Holder<'a> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& Holder_full_borrow_content::<'a>(t, self)();
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& (*self).chars |-> ?_ &*& (*self).n |-> ?_ &*& struct_Holder_padding(self);
    {
        //@ open Holder_full_borrow_content::<'a>(t, self)();
        //@ open_points_to(self);
        //@ open Holder_own::<'a>(t, _);
    }
}

fn main() {}
