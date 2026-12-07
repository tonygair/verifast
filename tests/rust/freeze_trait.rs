// `is_Freeze(typeid(Self))` through a trait. If a trait's own bound makes rustc guarantee `Self: Freeze` (see freeze_bound.rs for which bounds
// do), the generated contracts of its required fns ask for the fact. So the trait fn's contract can ask for it, and then those of its impls for a
// type parameter can too. Verified callers through the trait have to prove it. freeze_trait_refused.rs has what stays refused.

#![feature(freeze)]
#![feature(specialization)]
#![allow(dead_code)]
#![allow(incomplete_features)]

use std::marker::Freeze;

trait Marker {}
impl<T: Freeze> Marker for T {}

trait Op: Marker {
    fn op(x: *mut Self);
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);
}

impl<T: Marker> Op for T {
    fn op(_x: *mut T)
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {}
}

fn caller<T: Marker>(x: *mut T)
//@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
//@ ens thread_token(t);
{
    <T as Op>::op(x);
}

// The trait is bounded by the lang item itself, and the impl is in another module.
trait Direct: Freeze {
    fn op(x: *mut Self);
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);
}

mod other {
    impl<T: super::Freeze> super::Direct for T {
        fn op(_x: *mut T)
        //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
        //@ ens thread_token(t);
        {}
    }
}

// The trait has another parameter.
trait WithParam<U>: Marker {
    fn op(x: *mut Self, y: *mut U);
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);
}

impl<U, T: Marker> WithParam<U> for T {
    fn op(_x: *mut T, _y: *mut U)
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {}
}

// An impl fn may ask for less than the trait fn.
trait AsksMore: Marker {
    fn op(x: *mut Self);
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);
}

impl<T: Marker> AsksMore for T {
    fn op(_x: *mut T)
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t);
    {}
}

// The form of core's slice::sort::shared::smallsort: two impls, one specializes the other, and an impl of a trait without the bound calls them.
trait CopyMarker {}
impl<T: Copy> CopyMarker for T {}

trait SmallSortFreeze: Sized + Marker {
    fn threshold() -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);

    // `strip_pointer_metadata(v as pointer) as *Self` is `v as *Self`. In a trait, VeriFast doesn't use that Self is Sized.
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true &*&
        array::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len(), ?vs) &*&
        slice_ptr_valid::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len()) == true &*& foreach(vs, own::<Self>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len(), ?vs1) &*& foreach(vs1, own::<Self>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
}

impl<T: Marker> SmallSortFreeze for T {
    default fn threshold() -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 32;
    {
        32
    }

    default fn small_sort<F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {}
}

impl<T: Marker + CopyMarker> SmallSortFreeze for T {
    fn threshold() -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& result == 16;
    {
        16
    }

    fn small_sort<F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {}
}

trait SmallSort: Sized {
    fn threshold() -> usize;
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
}

// SmallSort's fns have no contract, so with -skip_specless_fns no verified code can call them through the trait, and the impl's bound counts.
impl<T: Marker> SmallSort for T {
    fn threshold() -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {
        <T as SmallSortFreeze>::threshold()
    }

    fn small_sort<F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {
        //@ produce_lifetime_token_static();
        <T as SmallSortFreeze>::small_sort(v, is_less);
    }
}

fn main() {}
