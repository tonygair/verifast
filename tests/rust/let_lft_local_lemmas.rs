// G320 (found in the attack of round 24). The type of x is not known outside the two local lemmas, and became *D<'k> in both. mk closes the chunk with 'k = 'static, and us opens it with its own 'k = k2. So 'static is included in k2.
#![allow(dead_code)]
use std::marker::PhantomData;
pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }
/*@
pred False() = false;
pred<'a> <D<'a>>.own(t, v) = lifetime_inclusion('static, 'a) == true;
fix nul<t>() -> *t { 0 as *t }
pred tp<T>(v: *T, t: *_) = t == typeid(T);
lem conv<T, U>()
    req typeid(T) == typeid(U) &*& (<T>.own)(?t, ?v);
    ens (<U>.own)(t, ?w);
{
}
@*/
unsafe fn nop()
//@ req true;
//@ ens true;
{
}
unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ let k2 = begin_lifetime();
    //@ let tstat = typeid(D<'static>);
    //@ produce_lifetime_token_static();
    {
        //@ let_lft 'm = 'static;
        nop();
        //@ tstat = typeid(D<'m>);
    }
    nop();
    let x: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        pred hid(t: *_) = tp(x, t);
        lem mk(kk: lifetime_t)
            req [?f]lifetime_token(kk) &*& kk == 'static;
            ens [f]lifetime_token(kk) &*& hid(tstat);
        {
            {
                let_lft 'k = kk;
                close tp::<D<'k>>(x, tstat); //~should_fail
                close hid(tstat);
            }
        }
        lem us(kk: lifetime_t)
            req [?f]lifetime_token(kk) &*& hid(tstat);
            ens [f]lifetime_token(kk) &*& lifetime_inclusion('static, kk) == true;
        {
            {
                let_lft 'k = kk;
                open hid(tstat);
                open tp::<D<'k>>(_, tstat); //~should_fail
                produce_lifetime_token_static();
                {
                    let_lft 'n = 'static;
                    close D_own::<'n>(currentThread, D::<'n> { x: 0 });
                    conv::<D<'n>, D<'k>>();
                    open D_own::<'k>(_, _);
                }
                leak [_]lifetime_token('static);
            }
        }
        @*/
        nop();
        //@ mk('static);
        //@ us(k2);
        /*@
        {
            end_lifetime(k2);
            assert [?g]lifetime_token('static);
            let f2 = lifetime_token_trade('static, g, k2);
            full_borrow_fake(k2, False);
            open_full_borrow(f2, k2, False);
            open False();
        }
        @*/
    }
}
fn main() {
    unsafe {
        boom();
        *(8 as *mut u8) = 1;
    }
}
