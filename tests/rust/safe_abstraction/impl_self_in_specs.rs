// verifast_options{ignore_unwind_paths}

// G71: in a fn of an impl block, `Self` in the spec and in ghost code is the impl's self type, as in Rust.
// Needed when one macro body is expanded into several impls (std's `searcher_methods!` in str/pattern.rs), where the
// spec cannot name the concrete type. In a trait, `Self` stays the trait's type parameter.

pub struct W(u8);

/*@
pred <W>.own(t, w) = w.0 < 10;
@*/

impl W {
    pub fn get(&mut self) -> u8
    //@ req thread_token(?t) &*& *self |-> ?w0 &*& <Self>.own(t, w0);
    //@ ens thread_token(t) &*& *self |-> w0 &*& <Self>.own(t, w0) &*& result < 10;
    {
        //@ open <Self>.own(t, w0);
        let r = self.0;
        //@ close <Self>.own(t, w0);
        r
    }
}

// A generic impl: `Self` is `Wrap<T>`, with the impl's own type parameter.
pub struct Wrap<T> {
    x: T,
}

/*@
pred<T> <Wrap<T>>.own(t, w) = <T>.own(t, w.x);

lem Wrap_drop<T>()
    req Wrap_own::<T>(?t, ?w);
    ens <T>.own(t, w.x);
{
    open Wrap_own::<T>(t, w);
}

lem Wrap_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Wrap_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Wrap_own::<T1>(t, Wrap::<T1> { x: upcast(v.x) });
{
    open Wrap_own::<T0>(t, v);
    own_mono::<T0, T1>(t, v.x);
    close Wrap_own::<T1>(t, Wrap::<T1> { x: upcast(v.x) });
}

lem Wrap_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& Wrap_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& Wrap_own::<T>(t1, v);
{
    open Wrap_own::<T>(t0, v);
    Send::send::<T>(t0, t1, v.x);
    close Wrap_own::<T>(t1, v);
}
@*/

impl<T> Wrap<T> {
    // `<Self>.own` is `<Wrap<T>>.own` here: opened through `Self`, closed through the written type.
    pub fn touch(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?w0 &*& <Self>.own(t, w0);
    //@ ens thread_token(t) &*& *self |-> w0 &*& <Self>.own(t, w0);
    {
        //@ open <Self>.own(t, w0);
        //@ close <Wrap<T>>.own(t, w0);
    }
}

// One macro body, two impls: `Self` is W in one expansion and V in the other. (Spec only: ghost statements in a
// macro-expanded body are a separate matter.)
pub struct V(u8);

/*@
pred <V>.own(t, v) = v.0 < 10;
@*/

macro_rules! getter {
    () => {
        pub fn first(&mut self) -> u8
        //@ req thread_token(?t) &*& [?f](*self |-> ?s0) &*& <Self>.own(t, s0);
        //@ ens thread_token(t) &*& [f](*self |-> s0) &*& <Self>.own(t, s0) &*& result == s0.0;
        {
            self.0
        }
    };
}

impl W {
    getter!();
}

impl V {
    getter!();
}

fn main() {}
