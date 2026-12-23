// Refused: a field that needs drop (here `x: T`) must still be owned after the struct's own `drop`, because the drop glue drops it
// next. A drop contract that does not give its ownership back is refused (see drop_anon_lifetime.rs for fields that need no drop).

struct G<'a, T> { r: &'a mut u8, x: T } //~should_fail

/*@

pred<'a, T> <G<'a, T>>.own(t, g) = <T>.own(t, g.x);

lem G_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& G_own::<'a1, T1>(t, G::<'a1, T1> { r: v.r as *_, x: upcast(v.x) });
{
    open G_own::<'a0, T0>(t, v);
    own_mono::<T0, T1>(t, v.x);
    close G_own::<'a1, T1>(t, G::<'a1, T1> { r: v.r as *_, x: upcast(v.x) });
}

lem G_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& G_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& G_own::<'a, T>(t1, v);
{
    open G_own::<'a, T>(t0, v);
    Send::send::<T>(t0, t1, v.x);
    close G_own::<'a, T>(t1, v);
}

@*/

impl<T> Drop for G<'_, T> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <G<'_0, T>>.own(t, v);
    //@ ens thread_token(t) &*& (*self).r |-> v.r &*& (*self).x |-> v.x &*& struct_G_padding(self);
    //@ on_unwind_ens false;
    {
        //@ open <G<'_0, T>>.own(t, v);
        //@ open_points_to(self);
        //@ leak <T>.own(t, v.x);
    }
}

fn main() {}
