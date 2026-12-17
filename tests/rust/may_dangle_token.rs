// S's `#[may_dangle] T` is accepted: T has no bounds, and S owns a T. But `drop` is verified without assuming that the lifetimes in T are
// alive. (For U's T, which is not marked, VeriFast does assume it.)
#![feature(dropck_eyepatch)]

pub struct S<T> { x: T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self)
    {
        //@ lifetime_token_trade(func_lft, 1/2, lft_of_type::<T>()); //~should_fail
        //@ assume(false);
    }
}

pub struct U<T> { x: T }

impl<T> Drop for U<T> {
    fn drop(&mut self)
    {
        //@ let q = lifetime_token_trade(func_lft, 1/2, lft_of_type::<T>());
        //@ lifetime_token_trade_back(q, lft_of_type::<T>());
        //@ assume(false);
    }
}

fn main() {}
