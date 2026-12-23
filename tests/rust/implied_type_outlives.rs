// A reference type `&'r X` is well formed only if every type parameter in X outlives 'r (Rust's implied bounds). The
// generated contract of a safe fn has these facts as preconditions, as it has the implied bounds between lifetimes:
// the body may use them, and a verified caller has to prove them.

pub struct Holder<T> {
    pub x: T,
}

pub fn get_mut<'a, T>(h: &'a mut Holder<T>) -> &'a mut Holder<T> {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    h
}

// The same with 'a early bound (named by callers below). The written bound `T: 'a` is not what gives the fact: VeriFast
// ignores written type-outlives bounds; the fact comes from the parameter's type, as for get_mut.
pub fn get_mut2<'a, T: 'a>(h: &'a mut Holder<T>) -> &'a mut Holder<T> {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    h
}

// A shared reference and a slice.
pub fn shared_slice<'a, 'b, T, V>(r: &'a Holder<T>, s: &'b [V]) -> usize {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    //@ assert lifetime_inclusion('b, lft_of_type::<V>()) == true;
    0
}

// A caller that has the fact itself passes it on.
pub fn caller<'a, T>(h: &'a mut Holder<T>) -> &'a mut Holder<T> {
    get_mut(h)
}

// A caller with a fresh lifetime proves the fact by intersecting it with func_lft, which outlives no type parameter of
// its own (func_lft is included in lft_of_type::<T>()).
unsafe fn fresh_caller<T>(p: *mut Holder<T>)
//@ req thread_token(?t) &*& t == currentThread &*& *p |-> ?h0 &*& <Holder<T>>.own(t, h0);
//@ ens thread_token(t) &*& *p |-> ?h1 &*& <Holder<T>>.own(t, h1);
{
    //@ let k0 = begin_lifetime();
    //@ let k = lifetime_intersection(k0, func_lft);
    //@ close_lifetime_intersection_token(1/2, k0, func_lft);
    //@ lifetime_intersection_symm(k0, func_lft);
    //@ lifetime_inclusion_intersection(func_lft, k0);
    //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<T>());
    //@ close <Holder<T>>.full_borrow_content(t, p)();
    //@ borrow(k, <Holder<T>>.full_borrow_content(t, p));
    {
        //@ let_lft 'a = k;
        let r = get_mut2/*@::<'a, T>@*/(&mut *p);
        //@ leak full_borrow(k, <Holder<T>>.full_borrow_content(t, r));
    }
    //@ open_lifetime_intersection_token(1/2, k0, func_lft);
    //@ end_lifetime(k0);
    //@ close_lifetime_intersection_dead_token(k0, func_lft);
    //@ borrow_end(k, <Holder<T>>.full_borrow_content(t, p));
    //@ open <Holder<T>>.full_borrow_content(t, p)();
}

fn main() {}
