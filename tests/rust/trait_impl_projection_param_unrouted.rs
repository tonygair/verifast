// A trait impl whose parameter T is bound only by a projection clause that VeriFast cannot instantiate (its trait argument is a
// fn pointer type): a call is not routed to the impl fn (and VeriFast does not crash); the trait fn's own contract is used.

trait Gen<F> {
    type Out;
}

struct Base {
    n: u8,
}

impl Gen<fn(u8)> for Base {
    type Out = u8;
}

struct W<I> {
    inner: I,
    count: usize,
}

/*@

pred<I> <W<I>>.own(t, s) = <I>.own(t, s.inner) &*& 0 <= s.count && s.count <= usize::MAX;

lem W_drop<I>()
    req W_own::<I>(?t, ?s);
    ens <I>.own(t, s.inner);
{
    open W_own::<I>(t, s);
}

lem W_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& W_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& W_own::<I1>(t, W::<I1> { inner: upcast(v.inner), count: upcast(v.count) });
{
    open W_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.inner);
    upcast_usize(v.count);
    close W_own::<I1>(t, W::<I1> { inner: upcast(v.inner), count: upcast(v.count) });
}

lem W_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(I)) == true &*& W_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& W_own::<I>(t1, v);
{
    open W_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.inner);
    close W_own::<I>(t1, v);
}

@*/

trait Step {
    fn step(&mut self) -> bool;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
}

impl<T, I: Gen<fn(u8), Out = T>> Step for W<I> {
    fn step(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <W<I>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> s0 &*& <W<I>>.own(t, s0) &*& result == false;
    {
        false
    }
}

// The call uses Step::step's own contract, which says nothing of the result (the impl fn's does), so this must fail.
unsafe fn call_step(w: &mut W<Base>) -> bool
//@ req thread_token(?t) &*& t == currentThread &*& *w |-> ?w0 &*& <W<Base>>.own(t, w0);
//@ ens thread_token(t) &*& *w |-> ?w1 &*& <W<Base>>.own(t, w1) &*& result == false; //~should_fail
{
    w.step()
}

// The same call, with only what the trait's contract gives.
unsafe fn call_step_ok(w: &mut W<Base>) -> bool
//@ req thread_token(?t) &*& t == currentThread &*& *w |-> ?w0 &*& <W<Base>>.own(t, w0);
//@ ens thread_token(t) &*& *w |-> ?w1 &*& <W<Base>>.own(t, w1);
{
    w.step()
}

fn main() {}
