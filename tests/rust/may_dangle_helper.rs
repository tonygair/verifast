// G255: fns that a `drop` with `#[may_dangle] T` can reach. Lifetimes inside T can be over when they run, so they are verified without assuming that
// these are alive, for each type parameter that can stand for a type that involves T.
#![feature(dropck_eyepatch)]

unsafe fn plain<T>()
//@ req true;
//@ ens true;
{
    //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<T>()); //~should_fail
    //@ assume(false);
    second::<u8, (T, u8)>();
}

// Reached through `plain`. X does not involve the marked parameter; Y does.
unsafe fn second<X, Y>()
//@ req true;
//@ ens true;
{
    //@ let q = lifetime_token_trade(func_lft, 1/2, lft_of_type::<X>());
    //@ lifetime_token_trade_back(q, lft_of_type::<X>());
    //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<Y>()); //~should_fail
    //@ assume(false);
}

mod m {
    pub mod n {
        pub unsafe fn in_module<T>()
        //@ req true;
        //@ ens true;
        {
            //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<T>()); //~should_fail
            //@ assume(false);
        }

        pub struct InModule<V> { v: V }

        impl<V> InModule<V> {
            pub unsafe fn method<U>()
            //@ req true;
            //@ ens true;
            {
                //@ let q = lifetime_token_trade(func_lft, 1/2, lft_of_type::<U>());
                //@ lifetime_token_trade_back(q, lft_of_type::<U>());
                //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<V>()); //~should_fail
                //@ assume(false);
            }
        }
    }
}

pub struct Wrap<V> { v: V }

impl<V> Wrap<V> {
    unsafe fn inherent()
    //@ req true;
    //@ ens true;
    {
        //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<V>()); //~should_fail
        //@ assume(false);
    }
}

pub trait Tr {
    unsafe fn required();
    //@ req true;
    //@ ens true;

    unsafe fn provided()
    //@ req true;
    //@ ens true;
    {
        //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<Self>()); //~should_fail
        //@ assume(false);
    }
}

impl<V> Tr for Wrap<V> {
    unsafe fn required()
    //@ req true;
    //@ ens true;
    {
        //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<V>()); //~should_fail
        //@ assume(false);
    }
}

// An ordinary destructor, which runs when `drop` returns.
pub struct Guard<V> { p: *mut V }

impl<V> Drop for Guard<V> {
    fn drop(&mut self)
    {
        //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<V>()); //~should_fail
        //@ assume(false);
    }
}

pub struct S<T> { x: T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self)
    {
        //@ assume(false);
        let _guard = Guard { p: &raw mut self.x };
        unsafe {
            plain::<T>();
            m::n::in_module::<T>();
            m::n::InModule::<T>::method::<u8>();
            Wrap::<T>::inherent();
            <Wrap<T> as Tr>::required();
            <Wrap<T> as Tr>::provided();
        }
    }
}

// No such `drop` can reach these.
unsafe fn not_reached<T>()
//@ req true;
//@ ens true;
{
    //@ let q = lifetime_token_trade(func_lft, 1/2, lft_of_type::<T>());
    //@ lifetime_token_trade_back(q, lft_of_type::<T>());
    plain::<T>();
}

pub struct U<T> { x: T }

impl<T> Drop for U<T> {
    fn drop(&mut self)
    {
        //@ assume(false);
        unsafe { not_reached::<T>(); }
    }
}

fn main() {}
