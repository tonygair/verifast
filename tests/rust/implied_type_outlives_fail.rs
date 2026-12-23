// Must-fail cases for the implied type-parameter bounds of generated contracts (see implied_type_outlives.rs).

pub struct Holder<T> {
    pub x: T,
}

pub fn get_mut<'a, T: 'a>(h: &'a mut Holder<T>) -> &'a mut Holder<T> {
    h
}

// A type parameter that is not under the reference gets no fact (a raw pointer gives none).
pub fn not_under_ref<'a, T, U>(r: &'a T, p: *const U) -> usize {
    //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true;
    //@ assert lifetime_inclusion('a, lft_of_type::<U>()) == true; //~should_fail
    0
}

// The bound goes one way only.
pub fn reversed<'a, T>(r: &'a T) -> usize {
    //@ assert lifetime_inclusion(lft_of_type::<T>(), 'a) == true; //~should_fail
    0
}

// Only an enclosing reference gives the bound: T: 'a here, but not T: 'c, since `s` does not contain T.
pub fn unrelated<'a, 'c, T>(r: &'a Holder<T>, s: &'c u8) -> usize {
    //@ assert lifetime_inclusion('c, lft_of_type::<T>()) == true; //~should_fail
    0
}

// A caller that does not prove the fact for a fresh lifetime is refused at the call.
unsafe fn fresh_caller<T>(p: *mut Holder<T>)
//@ req thread_token(?t) &*& t == currentThread &*& *p |-> ?h0 &*& <Holder<T>>.own(t, h0);
//@ ens thread_token(t) &*& *p |-> ?h1 &*& <Holder<T>>.own(t, h1);
{
    //@ let k = begin_lifetime();
    //@ close <Holder<T>>.full_borrow_content(t, p)();
    //@ borrow(k, <Holder<T>>.full_borrow_content(t, p));
    {
        //@ let_lft 'a = k;
        let r = get_mut/*@::<'a, T>@*/(&mut *p); //~should_fail
    }
    //@ assume(false);
}

// A trait impl fn does not get the fact: its contract must follow from the trait fn's, which does not have it.
pub trait Get<T> {
    fn get<'a>(&'a self, x: &'a T) -> usize;
}

impl<T> Get<T> for Holder<T> {
    fn get<'a>(&'a self, x: &'a T) -> usize {
        //@ assert lifetime_inclusion('a, lft_of_type::<T>()) == true; //~should_fail
        0
    }
}

fn main() {}
