// SOUNDNESS (G320): the end of the block of a `let_lft 'k` drops the chunks whose types mention 'k, but a caller or an outer loop can keep a part of such a
// chunk. If the type was not known yet when the chunk was made, it could become one that mentions 'k the next time that the block was executed, with
// another 'k. So if the type of a chunk is not known when the block begins or ends, it can never become one that mentions 'k. That also holds for the
// types in the body of a local predicate that is declared outside the block: its chunks have no type arguments. See also let_lft_loop.rs.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

/*@

pred False() = false;

pred<'a> <D<'a>>.own(t, v) = lifetime_inclusion('static, 'a) == true;

pred tp<T>(p: *T, t: *_) = t == typeid(T);

pred tpp<T>(p: *T; t: *_) = t == typeid(T);

lem tid<T>(p: *T) -> *_
    req true;
    ens result == typeid(T);
{
    return typeid(T);
}

lem fix_lft<'a>(p: *D<'a>)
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

unsafe fn fix_lft_<'a>(_p: *mut D<'a>)
//@ req true;
//@ ens true;
{
}

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// The let_lft is in a local lemma. Its caller has the chunk.
unsafe fn local_lemma()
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
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l(mode: i32, kk: lifetime_t, t0: *_) -> *_
            req [?q]lifetime_token(kk) &*&
                if mode == 0 { true } else { [1/2]tpp(p, t0) &*& if mode == 1 { kk == 'static } else { t0 == tstat } };
            ens [q]lifetime_token(kk) &*&
                if mode == 0 { tpp(p, result) } else { if mode == 1 { t0 == tstat } else { lifetime_inclusion('static, kk) == true } };
        {
            let r = t0;
            {
                let_lft 'k = kk;
                if mode == 0 {
                    close tpp(p, _);
                    assert tpp(p, ?t1);
                    r = t1;
                } else {
                    open [1/2]tpp(p, t0);
                    fix_lft::<'k>(p); //~should_fail
                    assert t0 == typeid(D<'k>);
                    if mode == 1 {
                    } else {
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
            }
            return r;
        }
        @*/
        nop();
        //@ let t0 = l(0, k2, tstat);
        //@ l(1, 'static, t0);
        //@ l(2, k2, t0);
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

// As local_lemma, but the two calls that use the chunk differ only after p's type has become known.
unsafe fn local_lemma_no_branch()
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
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l(mode: i32, kk: lifetime_t, t0: *_) -> *_
            req [?q]lifetime_token(kk) &*& (mode != 1 || kk == 'static) &*& (mode == 0 || mode == 1 || t0 == tstat) &*&
                if mode == 0 { true } else { [1/2]tp(p, t0) };
            ens [q]lifetime_token(kk) &*&
                if mode == 0 { tp(p, result) } else { if mode == 1 { t0 == tstat } else { lifetime_inclusion('static, kk) == true } };
        {
            let r = t0;
            {
                let_lft 'k = kk;
                if mode == 0 {
                    r = tid(p);
                    close tp(p, r);
                } else {
                    open [1/2]tp(p, t0);
                    fix_lft::<'k>(p); //~should_fail
                    assert t0 == typeid(D<'k>);
                    if mode == 1 {
                    } else {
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
            }
            return r;
        }
        @*/
        nop();
        //@ let t0 = l(0, k2, tstat);
        //@ l(1, 'static, t0);
        //@ l(2, k2, t0);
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

// The let_lft is in an inner loop. The outer loop keeps a part of the chunk.
unsafe fn nested_loops()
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
    //@ assert [?fs]lifetime_token('static);
    //@ let t0 = tstat;
    let p: *mut D<'_> = std::ptr::null_mut();
    let mut j = 0;
    loop {
        /*@
        inv lifetime_token(k2) &*& [fs]lifetime_token('static) &*& 0 <= j &*& j <= 3 &*&
            if j == 0 { true } else { [_]tp(p, t0) &*& (j == 1 || t0 == tstat) &*& (j == 1 || j == 2 || lifetime_inclusion('static, k2)) };
        @*/
        if j == 3 { break; }
        //@ let told = t0;
        let mut done = false;
        loop {
            /*@
            inv lifetime_token(k2) &*& [fs]lifetime_token('static) &*& j == 0 || t0 == told &*&
                if done {
                    if j == 0 { [_]tp(p, t0) } else { if j == 1 { t0 == tstat } else { lifetime_inclusion('static, k2) == true } }
                } else {
                    if j == 0 { true } else { [_]tp(p, t0) }
                };
            @*/
            if done { break; }
            //@ let kk = k2;
            //@ if j == 1 { kk = 'static; }
            {
                //@ let_lft 'k = kk;
                if j == 0 {
                    nop();
                    //@ t0 = tid(p);
                    //@ close tp(p, t0);
                    //@ leak tp(p, t0);
                } else {
                    //@ open [_]tp(p, t0);
                    fix_lft_/*@::<'k>@*/(p); //~should_fail
                    //@ assert t0 == typeid(D<'k>);
                    if j != 1 {
                        {
                            //@ let_lft 'n = 'static;
                            nop();
                            //@ close D_own::<'n>(currentThread, D::<'n> { x: 0 });
                            //@ conv::<D<'n>, D<'k>>();
                            //@ open D_own::<'k>(_, _);
                        }
                    }
                }
            }
            done = true;
        }
        j += 1;
    }
    //@ end_lifetime(k2);
    //@ let f2 = lifetime_token_trade('static, fs, k2);
    //@ full_borrow_fake(k2, False);
    //@ open_full_borrow(f2, k2, False);
    //@ open False();
}

// The chunk is inside one of a local predicate.
unsafe fn local_predicate()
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
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        pred lp(t: *_) = tpp(p, t);
        lem l(mode: i32, kk: lifetime_t, t0: *_) -> *_
            req [?q]lifetime_token(kk) &*&
                if mode == 0 { true } else { [1/2]lp(t0) &*& if mode == 1 { kk == 'static } else { t0 == tstat } };
            ens [q]lifetime_token(kk) &*&
                if mode == 0 { lp(result) } else { if mode == 1 { t0 == tstat } else { lifetime_inclusion('static, kk) == true } };
        {
            let r = t0;
            {
                let_lft 'k = kk;
                if mode == 0 {
                    close tpp(p, _);
                    assert tpp(p, ?t1);
                    close lp(t1);
                    r = t1;
                } else {
                    open [1/2]lp(t0);
                    open [1/2]tpp(p, t0);
                    fix_lft::<'k>(p); //~should_fail
                    assert t0 == typeid(D<'k>);
                    if mode == 1 {
                    } else {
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
            }
            return r;
        }
        @*/
        nop();
        //@ let t0 = l(0, k2, tstat);
        //@ l(1, 'static, t0);
        //@ l(2, k2, t0);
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

// A type that is not known when the block begins or ends can still become one that is known outside it.
unsafe fn good_local_lemma<'a>()
//@ req true;
//@ ens true;
{
    let p: *mut D<'_> = std::ptr::null_mut();
    //@ let k = begin_lifetime();
    {
        /*@
        pred lp(t: *_) = tp(p, t);
        lem l(kk: lifetime_t)
            req [?q]lifetime_token(kk);
            ens [q]lifetime_token(kk) &*& lp(typeid(D<'a>));
        {
            {
                let_lft 'k = kk;
                close tp(p, _);
                fix_lft::<'a>(p);
                close lp(typeid(D<'a>));
            }
        }
        @*/
        nop();
        //@ l(k);
        //@ open lp(_);
        //@ open tp(_, _);
    }
    //@ leak lifetime_token(k);
}

// A type that is only used inside the block can become one that mentions 'k.
unsafe fn good_inner_loop()
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        let mut j = 0;
        loop {
            //@ inv true;
            if j == 2 { break; }
            //@ let k = begin_lifetime();
            {
                //@ let_lft 'k = k;
                let q: *mut D<'_> = std::ptr::null_mut();
                //@ close tp(q, _);
                //@ fix_lft::<'k>(q);
                //@ open tp::<D<'k>>(q, _);
            }
            //@ leak lifetime_token(k);
            j = 2;
        }
        i = 2;
    }
}

fn main() {}
