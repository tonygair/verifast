// As trait_impl_projection_param.rs, with an iterator whose Item has a lifetime (as core's Split<'a, T, P>, Item = &'a [T]),
// and a forwarder Outer::next as core's SplitN::next: the result's own is of Option<&'a [T]>. (The impl's T := <I as
// Iterator>::Item is a copy of I's argument, whose lifetimes MIR erases; the copy's are tied to I's. Core's SplitN::next
// needs that; this smaller case also verifies without it.)

trait Source: Iterator {
    fn finish(&mut self) -> Option<Self::Item>;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
}

struct Counter<'a, T, P> where P: FnMut(&T) -> bool {
    n: &'a [T],
    p: P,
}

impl<'a, T, P> Iterator for Counter<'a, T, P> where P: FnMut(&T) -> bool {
    type Item = &'a [T];

    fn next(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Counter<'a, T, P>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Counter<'a, T, P>>.own(t, s1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    {
        //@ close std::option::Option_own::<&'a [T]>(t, std::option::Option::None);
        None
    }
}

impl<'a, T, P> Source for Counter<'a, T, P> where P: FnMut(&T) -> bool {
    fn finish(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Counter<'a, T, P>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Counter<'a, T, P>>.own(t, s1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    {
        //@ close std::option::Option_own::<&'a [T]>(t, std::option::Option::None);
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

struct Outer<'a, T, P> where P: FnMut(&T) -> bool {
    inner: Limited<Counter<'a, T, P>>,
}


impl<'a, T, P> Iterator for Outer<'a, T, P> where P: FnMut(&T) -> bool {
    type Item = &'a [T];

    fn next(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
    {
        //@ open <Self>.own(t, s0);
        //@ open_points_to(self);
        let r = self.inner.next();
        //@ assert ref_mut_end_token(?p, ?x);
        //@ end_ref_mut(p);
        //@ close_points_to(self);
        //@ assert *self |-> ?s1;
        //@ close <Self>.own(t, s1);
        r
    }
}


fn main() {}
