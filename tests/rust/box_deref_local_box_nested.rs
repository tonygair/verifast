// Must fail. rustc's drop glue for a partly moved Box emits `copy ((b.0: Outer).0: Raw) as *const T (Transmute)`. Raw has the
// shape that the built-in dereference of a crate-defined Box is read from (one field `pointer: NonNull<T>`), but it is b.0.0, not
// b.0: the program drops the D at Outer.inner.pointer, and Outer.pointer is another pointer. The exporter folds b.0.0 into the
// BoxAsNonNull of b.0 only when field 0 is a type of another crate (lib.rs, encode_place), so VeriFast must not read Outer.pointer
// here. The only deref (`*b`) is on a path that the precondition makes dead. Lines marked should_fail must be refused.
#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![feature(lang_items)]

use core::marker::PhantomData;
use core::ptr::NonNull;

pub struct Raw<T> {
    pointer: NonNull<T>,
    _m: PhantomData<T>,
}

pub struct Outer<T> {
    inner: Raw<T>,
    pointer: NonNull<T>,
}

#[lang = "owned_box"]
pub struct Box<T>(Outer<T>);

/*@
pred<T> <Outer<T>>.own(t, v) = true;

lem Outer_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Outer_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Outer_own::<T1>(t, Outer::<T1> { inner: upcast(v.inner), pointer: upcast(v.pointer) });
{
    open Outer_own::<T0>(t, v);
    close Outer_own::<T1>(t, Outer::<T1> { inner: upcast(v.inner), pointer: upcast(v.pointer) });
}

lem Outer_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(Outer<T>)) == true &*& Outer_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& Outer_own::<T>(t1, v);
{ open Outer_own::<T>(t0, v); close Outer_own::<T>(t1, v); }

pred<T> <Box<T>>.own(t, v) = true;

lem Box_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Box_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Box_own::<T1>(t, Box::<T1> { 0: upcast(v.0) });
{
    open Box_own::<T0>(t, v);
    close Box_own::<T1>(t, Box::<T1> { 0: upcast(v.0) });
}

lem Box_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(Box<T>)) == true &*& Box_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& Box_own::<T>(t1, v);
{ open Box_own::<T>(t0, v); close Box_own::<T>(t1, v); }
@*/

impl<T> Drop for Box<T> {
    fn drop(&mut self)
    {
        //@ open Box_full_borrow_content::<T>(_t, self)();
        //@ open Box_own::<T>(_t, ?v);
        //@ close Outer_own::<T>(_t, v.0);
    }
}

pub struct D { dst: *mut u8 }

/*@
pred <D>.own(t, v) = *v.dst |-> _;
@*/

impl Drop for D {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <D>.own(t, v);
    //@ ens false;
    //@ on_unwind_ens false;
    {
        //@ open <D>.own(t, v);
        //@ open_points_to(self);
        unsafe { *self.dst = 42; }
        loop {
            //@ inv true;
        }
    }
}

// The program drops the D at b.0.inner.pointer (reads its `dst` and writes through it), which the precondition says
// nothing about: it may dangle. VeriFast checks the drop at b.0.pointer instead. (D's drop then never returns, so the
// Box's own drop is never reached; that keeps the case small.)
pub unsafe fn f(b: Box<D>, c: bool)
//@ req thread_token(?t) &*& !c &*& *b.0.pointer.as_ptr() |-> ?d &*& <D>.own(t, d);
//@ ens thread_token(t);
{
    //@ close <Box<D>>.own(t, b);
    //@ open_points_to(&b);
    if c {
        let _x = *b;
    }
} //~should_fail
