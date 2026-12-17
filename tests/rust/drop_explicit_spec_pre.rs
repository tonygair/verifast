// verifast_options{ignore_unwind_paths}

// An explicit Drop::drop precondition must follow from `*self |-> v &*& own(v)`: generic drop sites (a Vec<T>, an
// Option<T>, drop_in_place::<T> in generic code) hold only that. Here own is `true`, so requiring the pointee is
// refused (should_fail at the impl).

struct NeedsMoreThanOwn { dst: *mut u8 }

/*@
pred <NeedsMoreThanOwn>.own(t, v) = true;
@*/

impl Drop for NeedsMoreThanOwn {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <NeedsMoreThanOwn>.own(t, v) &*& *v.dst |-> _; //~should_fail
    //@ ens thread_token(t) &*& (*self).dst |-> v.dst &*& struct_NeedsMoreThanOwn_padding(self) &*& *v.dst |-> 42;
    {
        //@ open <NeedsMoreThanOwn>.own(t, v);
        //@ open_points_to(self);
        unsafe { *self.dst = 42; }
    }
}

fn main() {}
