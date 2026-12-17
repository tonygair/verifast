// verifast_options{ignore_unwind_paths}

// SOUNDNESS. The body of a fn is verified for the lifetimes for which its trait bounds hold, so a call must use those.
// Rust has erased them from the call, and ghost code could choose others: in the generic arguments that it writes, or later, when it opens a result.

use std::marker::PhantomData;

unsafe trait Tr<'a>: Sized {
    unsafe fn get(x: u8) -> *const u8;
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, result));
}

unsafe fn inner<'x, F: Tr<'x>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('x, u8_full_borrow_content(t, result));
{
    <F as Tr<'x>>::get/*@::<F, 'x>@*/(0)
}

// An ordinary bound.

unsafe fn other_lifetime<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    inner::<'b, F>/*@::<'static, F>@*/() //~should_fail
}

unsafe fn same_lifetime<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    inner::<'b, F>/*@::<'b, F>@*/()
}

unsafe fn no_ghost_args<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    inner::<'b, F>()
}

unsafe fn really_static<F: Tr<'static>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    inner::<'static, F>()
}

unsafe fn every_lifetime<'b, F>() -> *const u8 where F: for<'r> Tr<'r>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    inner::<'b, F>/*@::<'static, F>@*/()
}

// The bound holds for both, and Rust has erased which one was meant.
unsafe fn two_bounds<'a, 'b, F: Tr<'a> + Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, result));
{
    inner::<'b, F>/*@::<'a, F>@*/() //~should_fail
}

// The bound of the caller is a subtrait's.

unsafe trait Sub<'a, 'c>: Tr<'c> {}

unsafe fn sub_other<'a, 'b, F: Sub<'a, 'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, result));
{
    inner::<'b, F>/*@::<'a, F>@*/() //~should_fail
}

unsafe fn sub_same<'a, 'b, F: Sub<'a, 'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    inner::<'b, F>()
}

// The bound of an impl block.

struct H<'x, F> { f: F, m: PhantomData<&'x u8> }

impl<'x, F: Tr<'x>> H<'x, F> {
    unsafe fn make() -> *const u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('x, u8_full_borrow_content(t, result));
    {
        <F as Tr<'x>>::get/*@::<F, 'x>@*/(0)
    }
}

unsafe fn impl_other<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    H::<'b, F>::make/*@::<'static, F>@*/() //~should_fail
}

unsafe fn impl_same<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    H::<'b, F>::make/*@::<'b, F>@*/()
}

// The bound holds because of an impl that has a bound itself.

struct Wrap<F> { f: F }

unsafe impl<'x, F: Tr<'x>> Tr<'x> for Wrap<F> {
    unsafe fn get(x: u8) -> *const u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('x, u8_full_borrow_content(t, result));
    {
        <F as Tr<'x>>::get/*@::<F, 'x>@*/(x)
    }
}

unsafe fn through_impl_other<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    inner::<'b, Wrap<F>>/*@::<'static, Wrap<F>>@*/() //~should_fail
}

unsafe fn through_impl_same<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    inner::<'b, Wrap<F>>()
}

// A trait call that VeriFast treats as a call of the impl's fn.

unsafe fn routed_other<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    <Wrap<F> as Tr<'b>>::get/*@::<'static, F>@*/(0) //~should_fail
}

unsafe fn routed_same<'b, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    <Wrap<F> as Tr<'b>>::get(0)
}

// A trait fn with a bound of its own.

unsafe trait Q: Sized {
    unsafe fn q<'x, F: Tr<'x>>(x: u8) -> *const u8;
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('x, u8_full_borrow_content(t, result));
}

unsafe fn trait_fn_other<'b, G: Q, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{
    <G as Q>::q::<'b, F>/*@::<G, 'static, F>@*/(0) //~should_fail
}

unsafe fn trait_fn_same<'b, G: Q, F: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{
    <G as Q>::q::<'b, F>/*@::<G, 'b, F>@*/(0)
}

// Drop: the bound is the struct's, and no call is written at all.

struct S<'x, F: Tr<'x>> { out: *mut *const u8, m: PhantomData<&'x u8>, f: PhantomData<F> }

/*@

pred<'x, F> <S<'x, F>>.own(t, s) = *s.out |-> _;

lem S_own_mono<'x0, 'x1, F0, F1>()
    req type_interp::<F0>() &*& type_interp::<F1>() &*& S_own::<'x0, F0>(?t, ?v) &*& lifetime_inclusion('x1, 'x0) == true &*& is_subtype_of::<F0, F1>() == true;
    ens type_interp::<F0>() &*& type_interp::<F1>() &*& S_own::<'x1, F1>(t, S::<'x1, F1> { out: v.out });
{
    open S_own::<'x0, F0>(t, v);
    close S_own::<'x1, F1>(t, S::<'x1, F1> { out: v.out });
}

pred got<'x>(t: thread_id_t, out: *mut *const u8) = *out |-> ?p &*& [_]frac_borrow('x, u8_full_borrow_content(t, p));

@*/

impl<'x, F: Tr<'x>> Drop for S<'x, F> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?v &*& <S<'x, F>>.own(t, v);
    //@ ens thread_token(t) &*& *self |-> v &*& got::<'x>(t, v.out);
    {
        //@ open <S<'x, F>>.own(t, v);
        unsafe {
            *self.out = <F as Tr<'x>>::get/*@::<F, 'x>@*/(0);
        }
        //@ close got::<'x>(t, v.out);
    }
}

unsafe fn drop_other<'b, F: Tr<'b>>(out: *mut *const u8)
//@ req thread_token(?t) &*& *out |-> _;
//@ ens thread_token(t) &*& got::<'static>(t, out);
{
    let s: S<'b, F> = S { out, m: PhantomData, f: PhantomData };
    //@ close <S<'static, F>>.own(t, s);
} //~should_fail

unsafe fn drop_same<'b, F: Tr<'b>>(out: *mut *const u8)
//@ req thread_token(?t) &*& *out |-> _;
//@ ens thread_token(t) &*& got::<'b>(t, out);
{
    let s: S<'b, F> = S { out, m: PhantomData, f: PhantomData };
    //@ close <S<'b, F>>.own(t, s);
}

// Equalities on associated types, with the lifetimes inside type arguments.

trait TrA<A> { type Out; }

//@ pred fact<F, A, X>() = typeid(<F as TrA<A>>::Out) == typeid(X);

unsafe fn learn<F: TrA<A, Out = X>, A, X>()
//@ req true;
//@ ens fact::<F, A, X>();
{
    //@ close fact::<F, A, X>();
}

unsafe fn equality_ghost_args<'a, G: TrA<&'a u8, Out = &'a u8>>()
//@ req true;
//@ ens typeid(&'a u8) == typeid(&'static u8);
{
    learn::<G, &'a u8, &'a u8>/*@::<G, &'a u8, &'static u8>@*/(); //~should_fail
}

// No ghost arguments at the call: `open` chose the lifetime.
unsafe fn equality_open<'a, 'b, G: TrA<&'a u8, Out = &'a u8>>(b: &'b u8)
//@ req true;
//@ ens typeid(&'a u8) == typeid(&'b u8);
{
    learn::<G, &'a u8, &'a u8>();
    learn::<G, &'a u8, &'a u8>();
    //@ open fact::<G, &'a u8, &'a u8>();
    //@ open fact::<G, &'a u8, &'b u8>(); //~should_fail
}

unsafe fn equality_same<'a, G: TrA<&'a u8, Out = &'a u8>>()
//@ req true;
//@ ens typeid(<G as TrA<&'a u8>>::Out) == typeid(&'a u8);
{
    learn::<G, &'a u8, &'a u8>();
    //@ open fact::<G, &'a u8, &'a u8>();
}

fn main() {}
