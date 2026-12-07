// SOUNDNESS (G320): a `let_lft 'k` in a loop can stand for another lifetime in each iteration. At the end of 'k's block, the chunks whose
// types mention 'k are dropped. If it only became known after the block that the type of a chunk mentions 'k, the chunk could go round the
// loop. So no type may be inferred to be one that mentions 'k after the end of its block. See also let_lft_names.rs.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

/*@

pred False() = false;

pred<'a> <D<'a>>.own(t, v) = lifetime_inclusion('static, 'a) == true;

pred tp_of<T>(p: *T, t: *_) = t == typeid(T);

lem same<T>(a: *T, b: *T)
    req true;
    ens true;
{
}

lem conv<T, U>()
    req typeid(T) == typeid(U) &*& (<T>.own)(?t, ?v);
    ens (<U>.own)(t, ?w);
{
}

@*/

unsafe fn mk<T>() -> *mut T
//@ req true;
//@ ens tp_of::<T>(result, typeid(T));
{
    let r = 0 as *mut T;
    //@ close tp_of::<T>(r, typeid(T));
    r
}

unsafe fn nul<T>() -> *mut T
//@ req true;
//@ ens true;
{
    0 as *mut T
}

unsafe fn fix_lft<'a>(_p: *mut D<'a>)
//@ req true;
//@ ens true;
{
}

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// 'k is 'static in the first iteration and k2 in the second.
unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ let k2 = begin_lifetime();
    //@ let ts = typeid(D<'static>);
    //@ produce_lifetime_token_static();
    {
        //@ let_lft 'm = 'static;
        nop();
        //@ ts = typeid(D<'m>);
    }
    let mut p = std::ptr::null_mut();
    let mut q = std::ptr::null_mut();
    let mut i = 0;
    loop {
        /*@
        inv lifetime_token(k2) &*& if i == 0 { true } else { i == 1 &*& tp_of(p, ts) };
        @*/
        if i == 2 { break; }
        //@ let k = k2;
        //@ if i == 0 { k = 'static; }
        //@ produce_lifetime_token_static();
        {
            //@ let_lft 'k = k;
            if i == 0 {
                p = mk::<D<'_>>();
                q = nul::<D<'_>>();
                fix_lft/*@::<'k>@*/(q);
            } else {
                //@ open tp_of(p, ts);
                //@ assert ts == typeid(D<'k>);
                //@ produce_lifetime_token_static();
                {
                    //@ let_lft 'n = 'static;
                    nop();
                    //@ close D_own::<'n>(currentThread, D::<'n> { x: 0 });
                    //@ conv::<D<'n>, D<'k>>();
                    //@ open D_own::<'k>(_, _);
                    //@ assert lifetime_inclusion('static, k2) == true;
                }
            }
        }
        nop();
        //@ same(p, q); //~should_fail
        /*@
        if i == 0 {
            open tp_of(p, _);
            close tp_of(p, ts);
            leak [_]lifetime_token(k);
        } else {
            end_lifetime(k2);
            produce_lifetime_token_static();
            assert [?f]lifetime_token('static);
            let f2 = lifetime_token_trade('static, f, k2);
            full_borrow_fake(k2, False);
            open_full_borrow(f2, k2, False);
            open False();
        }
        @*/
        i += 1;
    }
}

// The same two iterations, but the path of the second one is verified first, and there p's type would become known inside the block. The chunk
// for p was there when the block began, so that is refused.
unsafe fn other_order()
//@ req true;
//@ ens true;
{
    //@ let k2 = begin_lifetime();
    let mut p = std::ptr::null_mut();
    let mut i = 0;
    loop {
        //@ inv lifetime_token(k2) &*& 0 <= i &*& if i == 1 { tp_of(p, _) } else { true };
        if i == 2 { break; }
        //@ let k = k2;
        //@ if i == 0 { k = 'static; }
        //@ produce_lifetime_token_static();
        {
            //@ let_lft 'k = k;
            if i != 0 {
                fix_lft/*@::<'k>@*/(p); //~should_fail
                //@ if i == 1 { leak tp_of(p, _); }
            } else {
                p = mk::<D<'_>>();
            }
        }
        //@ leak [_]lifetime_token('static);
        i += 1;
    }
    //@ leak lifetime_token(k2);
}

// A let_lft in a loop is fine if what mentions it stays in its block.
unsafe fn good()
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv 0 <= i &*& i <= 2;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let p = mk::<D<'_>>();
            let q = nul::<D<'_>>();
            fix_lft/*@::<'k>@*/(q);
            //@ same(p, q);
            //@ open tp_of(p, ?t);
            //@ assert t == typeid(D<'k>);
        }
        //@ end_lifetime(k);
        //@ leak [_]lifetime_dead_token(k);
        i += 1;
    }
}

fn main() {}
