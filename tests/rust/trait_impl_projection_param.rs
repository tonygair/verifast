// A call of a trait fn on a struct whose trait impl has a type parameter that occurs only in a where-clause
// (`impl<T, I: Source<Item = T>> Iterator for Limited<I>`), as in core's GenericSplitN: the call must be routed
// to the impl fn, with T bound from the impl's projection clause (T := <I as Iterator>::Item).

trait Source: Iterator {
    fn finish(&mut self) -> Option<Self::Item>;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
}

struct Counter {
    n: u8,
}

impl Iterator for Counter {
    type Item = u8;

    fn next(&mut self) -> Option<u8>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Counter>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Counter>.own(t, s1) &*& <std::option::Option<u8>>.own(t, result);
    {
        //@ close std::option::Option_own::<u8>(t, std::option::Option::None);
        None
    }
}

impl Source for Counter {
    fn finish(&mut self) -> Option<u8>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Counter>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Counter>.own(t, s1) &*& <std::option::Option<u8>>.own(t, result);
    {
        //@ close std::option::Option_own::<u8>(t, std::option::Option::None);
        None
    }
}

struct Limited<I> {
    iter: I,
    count: usize,
}

/*@

pred<I> <Limited<I>>.own(t, s) = <I>.own(t, s.iter) &*& 0 <= s.count && s.count <= usize::MAX;

lem Limited_drop<I>()
    req Limited_own::<I>(?t, ?s);
    ens <I>.own(t, s.iter);
{
    open Limited_own::<I>(t, s);
}

lem Limited_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& Limited_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& Limited_own::<I1>(t, Limited::<I1> { iter: upcast(v.iter), count: upcast(v.count) });
{
    open Limited_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    upcast_usize(v.count);
    close Limited_own::<I1>(t, Limited::<I1> { iter: upcast(v.iter), count: upcast(v.count) });
}

lem Limited_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(I)) == true &*& Limited_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& Limited_own::<I>(t1, v);
{
    open Limited_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    close Limited_own::<I>(t1, v);
}

@*/

impl<T, I: Source<Item = T>> Iterator for Limited<I> {
    type Item = T;

    fn next(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Limited<I>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Limited<I>>.own(t, s1) &*& s1.count == if s0.count == 0 { 0 } else { s0.count - 1 } &*& <std::option::Option<T>>.own(t, result);
    {
        match self.count {
            0 => {
                //@ close std::option::Option_own::<T>(t, std::option::Option::None);
                None
            }
            1 => {
                //@ open Limited_own::<I>(t, s0);
                self.count -= 1;
                //@ points_to_limits(&(*self).iter);
                //@ produce_lifetime_token_static();
                let r = self.iter.finish();
                //@ end_ref_mut_::<I>();
                //@ assert *self |-> ?s1;
                //@ close Limited_own::<I>(t, s1);
                r
            }
            _ => {
                //@ open Limited_own::<I>(t, s0);
                self.count -= 1;
                //@ points_to_limits(&(*self).iter);
                let r = self.iter.next();
                //@ end_ref_mut_::<I>();
                //@ assert *self |-> ?s1;
                //@ close Limited_own::<I>(t, s1);
                r
            }
        }
    }
}

// <Limited<Counter> as Iterator>::next: the impl's T occurs only in `Source<Item = T>`. The call is routed to the impl
// fn, so its contract (count goes down by one) is the one used.
unsafe fn take_one(l: &mut Limited<Counter>)
//@ req thread_token(?t) &*& t == currentThread &*& *l |-> ?l0 &*& <Counter>.own(t, l0.iter) &*& l0.count == 5;
//@ ens thread_token(t) &*& *l |-> ?l1 &*& l1.count == 4;
{
    //@ close Limited_own::<Counter>(t, l0);
    let r = l.next();
    //@ open Limited_own::<Counter>(t, ?l1);
    //@ leak <std::option::Option<u8>>.own(t, r) &*& <Counter>.own(t, _);
    std::mem::forget(r);
}

// Must fail: the impl fn's contract says the count goes down by one, not two.
unsafe fn take_one_wrong(l: &mut Limited<Counter>)
//@ req thread_token(?t) &*& t == currentThread &*& *l |-> ?l0 &*& <Counter>.own(t, l0.iter) &*& l0.count == 5;
//@ ens thread_token(t) &*& *l |-> ?l1 &*& l1.count == 3; //~should_fail
{
    //@ close Limited_own::<Counter>(t, l0);
    let r = l.next();
    //@ open Limited_own::<Counter>(t, ?l1);
    //@ leak <std::option::Option<u8>>.own(t, r) &*& <Counter>.own(t, _);
    std::mem::forget(r);
}

fn main() {}
