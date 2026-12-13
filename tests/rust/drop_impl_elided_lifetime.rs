// verifast_options{ignore_unwind_paths}

// Ch10 (String's `impl Drop for Drain<'_>`): a Drop impl may write the struct's lifetime parameter as `'_`. VeriFast
// calls it '_0, and the drop contract is written in that name.

pub struct Holder<'a> {
    r: &'a u8,
    n: usize,
}

/*@

pred<'a> <Holder<'a>>.own(t, h) = true;

lem Holder_own_mono<'a0, 'a1>()
    req Holder_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Holder_own::<'a1>(t, Holder::<'a1> { r: v.r, n: upcast(v.n) });
{
    open Holder_own::<'a0>(t, v);
    close Holder_own::<'a1>(t, Holder::<'a1> { r: v.r, n: upcast(v.n) });
}

@*/

impl Drop for Holder<'_> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& [?qa]lifetime_token('_0) &*& Holder_full_borrow_content::<'_0>(t, self)();
    //@ ens thread_token(t) &*& [qa]lifetime_token('_0) &*& (*self).r |-> ?_ &*& (*self).n |-> ?_ &*& struct_Holder_padding(self);
    {
        //@ open Holder_full_borrow_content::<'_0>(t, self)();
        //@ open_points_to(self);
        //@ open Holder_own::<'_0>(t, _);
    }
}

fn main() {}
