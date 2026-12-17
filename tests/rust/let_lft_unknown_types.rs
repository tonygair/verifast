// SOUNDNESS (G320): if the typeid of a type that is not known yet is taken outside the block of a `let_lft 'k`, the type cannot become one that
// mentions 'k: in a loop, 'k can be another lifetime in each iteration, but the typeid stays the same. That also holds if the type is first made
// equal to another unknown type, whose typeid was taken inside the block. VeriFast reports the error where the typeid of one of them was first
// taken, not where the type becomes known. See also let_lft_loop.rs.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

pub struct W<T> { x: i32, m: PhantomData<*mut T> }

/*@

lem tpf<T>(p: *T) -> *_
    req true;
    ens result == typeid(T);
{
    return typeid(T);
}

lem same<T>(a: *T, b: *T)
    req true;
    ens true;
{
}

@*/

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

unsafe fn wrap<T>(_p: *mut T, _w: *mut W<T>)
//@ req true;
//@ ens true;
{
}

unsafe fn direct()
//@ req true;
//@ ens true;
{
    let p = nul::<D<'_>>(); //~should_fail
    //@ let ts = tpf(p);
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            fix_lft/*@::<'k>@*/(p);            //@ assert ts == typeid(D<'k>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

unsafe fn through_another()
//@ req true;
//@ ens true;
{
    let p = nul::<D<'_>>();
    //@ let ts = tpf(p);
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let q = nul::<D<'_>>(); //~should_fail
            //@ let tq = tpf(q);
            //@ same(p, q);
            fix_lft/*@::<'k>@*/(q);            //@ assert ts == typeid(D<'k>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

unsafe fn through_another_2()
//@ req true;
//@ ens true;
{
    let p = nul::<D<'_>>(); //~should_fail
    //@ let ts = tpf(p);
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let q = nul::<D<'_>>();
            //@ let tq = tpf(q);
            //@ same(q, p);
            fix_lft/*@::<'k>@*/(q);            //@ assert ts == typeid(D<'k>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

// Three unknown types
unsafe fn through_two_others()
//@ req true;
//@ ens true;
{
    let p = nul::<D<'_>>();
    //@ let ts = tpf(p);
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let q = nul::<D<'_>>();
            //@ let tq = tpf(q);
            let r = nul::<D<'_>>(); //~should_fail
            //@ let tr = tpf(r);
            //@ same(q, r);
            //@ same(p, q);
            fix_lft/*@::<'k>@*/(r);            //@ assert ts == typeid(D<'k>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

// The unknown type is inside the type of w.
unsafe fn inside_another()
//@ req true;
//@ ens true;
{
    let w = nul::<W<D<'_>>>(); //~should_fail
    //@ let ts = tpf(w);
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let q = nul::<D<'_>>();
            //@ let tq = tpf(q);
            wrap::<D<'_>>(q, w);
            fix_lft/*@::<'k>@*/(q);            //@ assert ts == typeid(W<D<'k>>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

// Inside the block, unknown types can still be made equal, and become types that mention 'k.
unsafe fn good()
//@ req true;
//@ ens true;
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i == 2 { break; }
        //@ let k = begin_lifetime();
        {
            //@ let_lft 'k = k;
            let p = nul::<D<'_>>();
            //@ let tp = tpf(p);
            let q = nul::<D<'_>>();
            //@ let tq = tpf(q);
            let w = nul::<W<D<'_>>>();
            //@ let tw = tpf(w);
            //@ same(p, q);
            wrap::<D<'_>>(q, w);
            fix_lft/*@::<'k>@*/(q);
            //@ assert tp == typeid(D<'k>) &*& tq == tp &*& tw == typeid(W<D<'k>>);
        }
        //@ leak lifetime_token(k);
        i = 2;
    }
}

// So can a type whose typeid was taken before the block, if it becomes one that was known there.
unsafe fn good_outer<'a>()
//@ req true;
//@ ens true;
{
    let p = nul::<D<'_>>();
    //@ let ts = tpf(p);
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        let q = nul::<D<'_>>();
        //@ let tq = tpf(q);
        //@ same(p, q);
        fix_lft/*@::<'a>@*/(q);
        //@ assert ts == typeid(D<'a>) &*& tq == ts;
    }
    //@ leak lifetime_token(k);
}

fn main() {}
