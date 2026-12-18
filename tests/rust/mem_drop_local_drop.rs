// verifast_options{ignore_unwind_paths}

// Ch10 G1 (String::retain's `drop(guard)`): a call `std::mem::drop(x)` that moves a struct of this crate with a Drop impl
// and no field that needs drop (the G43 case) is verified as a drop of `x` at the call: a call of the impl's `drop`
// against its explicit spec. `mem::drop`'s body is empty, so that is all the call does. Before, the call only consumed
// `.own`, and the caller could not know that the drop ran. Every other `mem::drop` call, `mem::forget`, and a fn of this
// crate that happens to be called `drop` are unchanged: their callers learn nothing about the value.

#![allow(dead_code)]

pub struct Cell0 { v: u8 }

/*@

pred<'a> <G<'a>>.own(t, g) = (*g.s).v |-> ?_;

lem G_own_mono<'a0, 'a1>()
    req G_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens G_own::<'a1>(t, G::<'a1> { s: v.s, n: upcast(v.n) });
{
    open G_own::<'a0>(t, v);
    close G_own::<'a1>(t, G::<'a1> { s: v.s, n: upcast(v.n) });
}

pred <K>.own(t, k) = true;

pred <H>.own(t, h) = (*h.p).v |-> ?_ &*& <K>.own(t, h.extra);

@*/

// A guard like String::retain's SetLenOnDrop: it holds `&mut`, and its drop writes through it.
pub struct G<'a> { s: &'a mut Cell0, n: usize }

impl<'a> Drop for G<'a> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <G<'a>>.own(t, v);
    //@ ens thread_token(t) &*& (*self).s |-> v.s &*& (*self).n |-> ?_ &*& struct_G_padding(self) &*& (*v.s).v |-> 7;
    {
        //@ open <G<'a>>.own(t, v);
        //@ open_points_to(self);
        self.s.v = 7;
    }
}

// A struct with a Drop impl and a field that needs drop: not the G43 case, so `mem::drop` stays a plain call.
pub struct K { k: u8 }

impl Drop for K {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <K>.own(t, v);
    //@ ens thread_token(t) &*& (*self).k |-> v.k &*& struct_K_padding(self);
    {
        //@ open <K>.own(t, v);
        //@ open_points_to(self);
    }
}

pub struct H { p: *mut Cell0, extra: K }

impl Drop for H {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <H>.own(t, v);
    //@ ens thread_token(t) &*& (*self).p |-> v.p &*& (*self).extra |-> v.extra &*& struct_H_padding(self) &*& (*v.p).v |-> 7 &*& <K>.own(t, v.extra);
    {
        //@ open <H>.own(t, v);
        //@ open_points_to(self);
        unsafe { (*self.p).v = 7; }
    }
}

unsafe fn drop<T>(_x: T)
//@ req thread_token(?t) &*& <T>.own(t, _x);
//@ ens thread_token(t);
{
    //@ leak <T>.own(t, _x);
    std::mem::forget(_x);
}

// ---- Should pass ----

// The caller sees what the guard's drop did.
unsafe fn sees_drop(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7 &*& result == 7;
{
    let g = G { s: c, n: 0 };
    //@ close <G<'static>>.own(t, g);
    std::mem::drop(g);
    c.v
}

// The same through the prelude path `core::mem::drop`.
unsafe fn sees_drop_core_path(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7 &*& result == 7;
{
    let g = G { s: c, n: 1 };
    //@ close <G<'static>>.own(t, g);
    core::mem::drop(g);
    c.v
}

// ---- Should fail ----

// The drop writes 7, not 8.
unsafe fn wrong_value(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 8; //~should_fail
{
    let g = G { s: c, n: 0 };
    //@ close <G<'static>>.own(t, g);
    std::mem::drop(g);
    0
}

// `mem::forget` does not run the drop: the caller has given its Cell0 away and gets nothing back.
unsafe fn forget_is_not_drop(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7; //~should_fail
{
    let g = G { s: c, n: 0 };
    //@ close <G<'static>>.own(t, g);
    std::mem::forget(g);
    0
}

// A fn of this crate called `drop` is not `mem::drop`.
unsafe fn local_fn_named_drop(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7; //~should_fail
{
    let g = G { s: c, n: 0 };
    //@ close <G<'static>>.own(t, g);
    drop(g);
    0
}

// A `mem::drop` call written with ghost generic args stays a call (the author chose its arguments): nothing is seen.
unsafe fn ghost_args_stay_a_call(c: &mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7; //~should_fail
{
    let g = G { s: c, n: 0 };
    //@ close <G<'static>>.own(t, g);
    std::mem::drop/*@::<G<'static>> @*/(g);
    0
}

// A field that needs drop: `mem::drop` stays a call that consumes `.own`, so the drop's write is not seen.
unsafe fn field_needs_drop(c: *mut Cell0) -> u8
//@ req thread_token(?t) &*& (*c).v |-> ?x;
//@ ens thread_token(t) &*& (*c).v |-> 7; //~should_fail
{
    let extra = K { k: 0 };
    //@ close <K>.own(t, extra);
    let h = H { p: c, extra };
    //@ close <H>.own(t, h);
    std::mem::drop(h);
    0
}

fn main() {}
