// A Drop impl whose self type has an anonymous lifetime (`impl<T> Drop for S<'_, T>`, as alloc's binary_heap::Hole). The MIR exporter
// names the impl's lifetime '_0. The drop's contract asks back the points-to of each field, and the ownership only of the fields that
// need drop: here none (a `&mut`, a `ManuallyDrop<T>` and a `usize`). The guard has written its element back, so it no longer owns it.
// Also: in the variance obligation S_own_mono, the field `e: ManuallyDrop<T>` is taken unchanged, because T is invariant in S (it is
// behind a `&mut`), so its type is the same in both instantiations. See drop_anon_lifetime_fail_*.rs for what is refused.

use std::mem::ManuallyDrop;

struct S<'a, T> { r: &'a mut T, e: ManuallyDrop<T>, n: usize }

/*@

pred<'a, T> <S<'a, T>>.own(t, s) = *s.r |-> ?old &*& <T>.own(t, s.e);

lem S_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& S_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& S_own::<'a1, T>(t, S::<'a1, T> { r: v.r, e: v.e, n: upcast(v.n) });
{
    open S_own::<'a0, T>(t, v);
    upcast_usize(v.n);
    close S_own::<'a1, T>(t, S::<'a1, T> { r: v.r, e: v.e, n: upcast(v.n) });
}

lem S_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& S_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& S_own::<'a, T>(t1, v);
{
    open S_own::<'a, T>(t0, v);
    Send::send::<T>(t0, t1, v.e);
    close S_own::<'a, T>(t1, v);
}

@*/

impl<T> Drop for S<'_, T> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <S<'_0, T>>.own(t, v);
    //@ ens thread_token(t) &*& (*self).r |-> v.r &*& (*self).e |-> v.e &*& (*self).n |-> v.n &*& struct_S_padding(self) &*& *v.r |-> v.e &*& <T>.own(t, v.e);
    //@ on_unwind_ens false;
    {
        //@ open <S<'_0, T>>.own(t, v);
        //@ open_points_to(self);
        unsafe {
            //@ let pe = precreate_ref(&(*self).e);
            //@ init_ref_readonly(pe, 1/2);
            let src = &*self.e;
            //@ points_to_limits::<T>(pe as *T);
            //@ points_to_limits::<T>(v.r as *T);
            //@ close [1/2]array::<T>(pe as *T + 1, 0, nil);
            //@ close [1/2]array::<T>(pe as *T, 1, _);
            //@ close array::<T>(v.r as *T + 1, 0, nil);
            //@ close array::<T>(v.r as *T, 1, _);
            //@ array_to_array_::<T>(v.r as *T);
            std::ptr::copy_nonoverlapping(src, self.r, 1);
            //@ open [1/2]array::<T>(pe as *T, 1, _);
            //@ open [1/2]array::<T>(pe as *T + 1, 0, _);
            //@ end_ref_readonly(pe);
            //@ open array::<T>(v.r as *T, 1, _);
            //@ open array::<T>(v.r as *T + 1, 0, _);
        }
    }
}

// The guard moves x out of *p and writes it back when it is dropped.
unsafe fn take_and_put_back<T>(p: *mut T)
//@ req thread_token(?t) &*& *p |-> ?x0 &*& <T>.own(t, x0);
//@ ens thread_token(t) &*& *p |-> x0 &*& <T>.own(t, x0);
//@ on_unwind_ens false;
{
    let x = std::ptr::read(p);
    let s = S { r: &mut *p, e: ManuallyDrop::new(x), n: 0 };
    //@ close <S<'static, T>>.own(t, s);
}

fn main() {}
