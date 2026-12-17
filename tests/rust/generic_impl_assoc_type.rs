// G75: the associated types of a GENERIC trait impl, `impl<C> Pat for P<C> { type S<'a> = Inner<'a, C>; }`:
// `<P<X> as Pat>::S<'x>` is Inner<'x, X>, for every X and 'x. So ghost code can use the fields of a struct field
// declared with such a projection (as std's `CharSliceSearcher` in str/pattern.rs), also in a user-defined `.own`.
// The refused cases are in generic_impl_assoc_type_{wrong_impl,two_impls,names}.rs: each is a static error, which ends
// the verification of its file.

// The first fn body of the crate is one that the frontend generates (the check that this spec follows from the generated
// contract). It does not have the equalities; the `.own` below must see them all the same.
pub trait Safe {
    fn touch(&mut self);
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

pub trait Pat {
    type S<'a>;
}

pub struct Inner<'a, C> {
    n: u8,
    h: &'a u8,
    c: C,
}

pub struct P<C>(C);

impl<C> Pat for P<C> {
    type S<'a> = Inner<'a, C>;
}

// A second generic impl, for another type.
pub struct Other<'a, C> {
    m: u8,
    h: &'a u8,
    c: C,
}

pub struct Q<C>(C);

impl<C> Pat for Q<C> {
    type S<'a> = Other<'a, C>;
}

// A blanket impl of the same trait: P<C> and Q<C> never implement FnMut, so this impl never applies to them.
pub struct ByFn<F>(F);

impl<F> Pat for F where F: FnMut(char) -> bool {
    type S<'a> = ByFn<F>;
}

// The projection at [char; N], at a type param and at a reference type.
pub struct ArrayWrapper<'a, const N: usize>(<P<[char; N]> as Pat>::S<'a>);
pub struct OtherWrapper<'a, C>(<Q<C> as Pat>::S<'a>);
pub struct RefWrapper<'a, 'b>(<P<&'b u8> as Pat>::S<'a>);

/*@

pred<'a, 'b> <RefWrapper<'a, 'b>>.own(t, w) = (w.0).n < 10;

lem RefWrapper_own_mono<'a0, 'a1, 'b0, 'b1>()
    req RefWrapper_own::<'a0, 'b0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true;
    ens RefWrapper_own::<'a1, 'b1>(t, RefWrapper::<'a1, 'b1> { 0: upcast(v.0) });
{
    assume(false);
}

lem RefWrapper_drop<'a, 'b>()
    req RefWrapper_own::<'a, 'b>(?_t, ?_v);
    ens <Inner<'a, &'b u8>>.own(_t, _v.0);
{
    assume(false);
}

@*/

unsafe fn array_n<'a, const N: usize>(w: *mut ArrayWrapper<'a, N>) -> u8
//@ req (*w).0.n |-> ?n;
//@ ens (*w).0.n |-> n &*& result == n;
{
    (*w).0.n
}

unsafe fn array_n_wrong<'a, const N: usize>(w: *mut ArrayWrapper<'a, N>) -> u8
//@ req (*w).0.n |-> ?n;
//@ ens (*w).0.n |-> n &*& result == n + 1; //~should_fail
{
    (*w).0.n
}

unsafe fn other_m<'a, C>(w: *mut OtherWrapper<'a, C>) -> u8
//@ req (*w).0.m |-> ?m;
//@ ens (*w).0.m |-> m &*& result == m;
{
    (*w).0.m
}

unsafe fn ref_n<'a, 'b>(w: *mut RefWrapper<'a, 'b>) -> u8
//@ req *w |-> ?v &*& <RefWrapper<'a, 'b>>.own(?t, v);
//@ ens *w |-> v &*& <RefWrapper<'a, 'b>>.own(t, v) &*& result == (v.0).n &*& result < 10;
{
    //@ open <RefWrapper<'a, 'b>>.own(t, v);
    //@ open_points_to(w);
    //@ open_points_to(&(*w).0);
    let r = (*w).0.n;
    //@ close_points_to(&(*w).0);
    //@ close_points_to(w);
    //@ close <RefWrapper<'a, 'b>>.own(t, v);
    r
}

// The own is not contradictory: opening it does not prove false.
unsafe fn ref_n_wrong<'a, 'b>(w: *mut RefWrapper<'a, 'b>)
//@ req *w |-> ?v &*& <RefWrapper<'a, 'b>>.own(?t, v);
//@ ens true;
{
    //@ open <RefWrapper<'a, 'b>>.own(t, v);
    //@ assert false; //~should_fail
}

// The right-hand side may be a projection on the impl's param (see generic_impl_assoc_type_names.rs).
pub trait Tr {
    type A;
}

impl Tr for char {
    type A = bool;
}

pub trait Pat2 {
    type S;
}

pub struct Inner2<T> {
    x: T,
}

pub struct P2<C>(C);

impl<C: Tr> Pat2 for P2<C> {
    type S = Inner2<<C as Tr>::A>;
}

unsafe fn first<C: Tr<A = u8>>(s: *mut <P2<C> as Pat2>::S) -> u8
//@ req (*s).x |-> ?x;
//@ ens (*s).x |-> x &*& result == x;
{
    (*s).x
}

unsafe fn second(s: *mut <P2<char> as Pat2>::S) -> bool
//@ req (*s).x |-> ?x;
//@ ens (*s).x |-> x &*& result == x;
{
    (*s).x
}

fn main() {}
