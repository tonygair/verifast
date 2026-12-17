// SOUNDNESS (G320): two blocks can each have a `let_lft 'k`. They are different lifetimes, also for a type that was made in the first
// block and is used in the second: in a chunk's type arguments, or as a lifetime that is inferred later.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

/*@

pred False() = false;
pred is_lft<'a>(k: lifetime_t) = k == 'a;
pred is_type<T>(t: *_) = t == typeid(T);

pred<'a> <D<'a>>.own(t, v) = lifetime_inclusion('static, 'a) == true;

lem conv<T, U>()
    req typeid(T) == typeid(U) &*& (<T>.own)(?t, ?v);
    ens (<U>.own)(t, ?w);
{
}

@*/

unsafe fn mk<T>() -> *mut T
//@ req true;
//@ ens is_type::<T>(typeid(T));
{
    //@ close is_type::<T>(typeid(T));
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

// The same name twice is fine.
unsafe fn same_name(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k1 = begin_lifetime();
    //@ let k2 = begin_lifetime();
    {
        //@ let_lft 'k = k1;
        let p = mk::<D<'_>>();
        fix_lft/*@::<'k>@*/(p);
        //@ open is_type(_);
        //@ close is_lft::<'k>(k1);
        //@ open is_lft::<'k>(k1);
    }
    {
        //@ let_lft 'k = k2;
        let p = mk::<D<'_>>();
        fix_lft/*@::<'k>@*/(p);
        //@ open is_type(_);
        //@ close is_lft::<'k>(k2);
        //@ open is_lft::<'k>(k2);
    }
    if b {
        //@ let_lft 'k = k1;
        let p = mk::<D<'_>>();
        fix_lft/*@::<'k>@*/(p);
        //@ leak is_type(_);
    } else {
        //@ let_lft 'k = k2;
        let p = mk::<D<'_>>();
        fix_lft/*@::<'k>@*/(p);
        //@ leak is_type(_);
    }
    //@ leak lifetime_token(k1) &*& lifetime_token(k2);
}

unsafe fn chunk()
//@ req true;
//@ ens true;
{
    //@ let k1 = begin_lifetime();
    //@ let k2 = begin_lifetime();
    {
        //@ let_lft 'k = k1;
        //@ close is_lft::<'k>(k1);
    }
    {
        //@ let_lft 'k = k2;
        //@ open is_lft::<'k>(k1); //~should_fail
        //@ assert k1 == k2;
    }
    //@ leak lifetime_token(k1) &*& lifetime_token(k2);
}

unsafe fn inferred()
//@ req true;
//@ ens true;
{
    let p;
    //@ let k1 = begin_lifetime();
    //@ let k2 = begin_lifetime();
    //@ let t1 = typeid(D<'static>);
    {
        //@ let_lft 'k = k1;
        p = mk::<D<'_>>();
        //@ t1 = typeid(D<'k>);
    }
    {
        //@ let_lft 'k = k2;
        fix_lft/*@::<'k>@*/(p); //~should_fail
        //@ open is_type(_);
        //@ assert t1 == typeid(D<'k>);
    }
    //@ leak lifetime_token(k1) &*& lifetime_token(k2);
}

// As `inferred`, to `false`.
unsafe fn boom()
//@ req true;
//@ ens false;
{
    let p;
    //@ let k2 = begin_lifetime();
    //@ produce_lifetime_token_static();
    {
        //@ let_lft 'm = 'static;
        {
            //@ let_lft 'k = 'static;
            p = mk::<D<'_>>();
        }
        {
            //@ let_lft 'k = k2;
            fix_lft/*@::<'k>@*/(p); //~should_fail
            //@ open is_type(_);
            //@ assert typeid(D<'m>) == typeid(D<'k>);
            //@ close D_own::<'m>(currentThread, D::<'m> { x: 0 });
            //@ conv::<D<'m>, D<'k>>();
            //@ open D_own::<'k>(_, _);
            //@ assert lifetime_inclusion('static, k2) == true;
        }
    }
    //@ end_lifetime(k2);
    //@ produce_lifetime_token_static();
    //@ assert [?q]lifetime_token('static);
    //@ let q2 = lifetime_token_trade('static, q, k2);
    //@ full_borrow_fake(k2, False);
    //@ open_full_borrow(q2, k2, False);
    //@ open False();
}

// One declaration, with another lifetime on each path. The path where `b` holds, verified first, makes p's type and leaves it open.
unsafe fn two_paths(b: bool)
//@ req true;
//@ ens true;
{
    let p;
    //@ let k1 = begin_lifetime();
    //@ let k2 = begin_lifetime();
    //@ let k = k1;
    //@ let t1 = typeid(D<'static>);
    //@ let t2 = typeid(D<'static>);
    {
        //@ let_lft 'i = k1;
        //@ t1 = typeid(D<'i>);
    }
    {
        //@ let_lft 'j = k2;
        //@ t2 = typeid(D<'j>);
    }
    if b {
        nop();
    } else {
        nop();
        //@ k = k2;
    }
    {
        //@ let_lft 'k = k;
        p = mk::<D<'_>>();
        //@ open is_type(_); // MIR has the branch that aborts outside the block, so the chunk would leave it there.
        if b {
            std::process::abort();
        }
        fix_lft/*@::<'k>@*/(p);
        //@ assert typeid(D<'k>) == t2;
        //@ assert t1 == t2; //~should_fail
    }
    //@ leak lifetime_token(k1) &*& lifetime_token(k2);
}

// A declaration still may not hide a lifetime that is in scope.
unsafe fn nested<'k>(_p: *mut D<'k>)
//@ req true;
//@ ens true;
{
    //@ let k1 = begin_lifetime();
    {
        //@ let_lft 'k = k1; //~should_fail
    }
    //@ leak lifetime_token(k1);
}

fn main() {}
