// A `let_lft` that is not the first thing in its block has the scope of the next statement, or of the tail expression
// (Part A of designs/PROPOSAL_verifast_ch21_three_limits_2026-12-16.md). It is the existing `let_lft` around an
// implicit one-statement block: the half of the lifetime token held back while it runs, given back at its end, and the
// chunks whose types mention the lifetime dropped at both ends (G320). Also: a `let_lft` block (first in its block)
// whose block ends with a tail expression (before, rustc refused the tag after it).
//
// The should_fail lines are the attack plan's cases 1 to 6 for Part A. Case 7 (a `let_lft` where a statement cannot
// be) is in let_lft_stmt_scope_not_stmt*.rs.

#![allow(dead_code)]

use std::marker::PhantomData;

pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }

/*@

pred tok<T>() = true;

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

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

unsafe fn needs_token<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
{
}

unsafe fn id_lft<'a>(x: u8) -> u8
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& result == x;
{
    x
}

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

// ---- Should pass ----

// The scope is the call statement; after it the whole token is back, so the lifetime can end.
unsafe fn call_stmt()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    needs_token/*@::<'k>@*/();
    //@ end_lifetime(k);
}

// A `let` statement.
unsafe fn let_stmt() -> u8
//@ req true;
//@ ens result == 7;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let r = id_lft/*@::<'k>@*/(7);
    //@ end_lifetime(k);
    r
}

// The tail expression of an inner block.
unsafe fn tail_of_inner_block() -> u8
//@ req true;
//@ ens result == 3;
{
    //@ let k = begin_lifetime();
    let r = {
        nop();
        //@ let_lft 'k = k;
        id_lft/*@::<'k>@*/(3)
    };
    //@ end_lifetime(k);
    r
}

// The tail expression of the function body, followed by a ghost command: the scope ends before it, so the ghost
// command can end the lifetime (the shape of Ch21's byteset_create).
unsafe fn tail_then_ghost() -> u8
//@ req true;
//@ ens result == 5;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    id_lft/*@::<'k>@*/(5)
    //@ end_lifetime(k);
}

// The same with a block comment ghost command.
unsafe fn tail_then_ghost_block() -> u8
//@ req true;
//@ ens result == 5;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    id_lft/*@::<'k>@*/(5)
    /*@ { end_lifetime(k); } @*/
}

// A `let_lft` block (first in its block) whose block ends with a tail expression.
unsafe fn block_tail() -> u8
//@ req true;
//@ ens result == 3;
{
    //@ let k = begin_lifetime();
    let r = {
        //@ let_lft 'a = k;
        id_lft/*@::<'a>@*/(3)
    };
    //@ end_lifetime(k);
    r
}

// A block-like statement: the scope ends at its `}` (the next statement is outside it).
unsafe fn block_like(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if b { needs_token/*@::<'k>@*/(); } else { nop(); }
    nop();
    //@ end_lifetime(k);
}

// A block-like statement followed by a ghost command: the scope ends before it.
unsafe fn block_like_then_ghost(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if b { needs_token/*@::<'k>@*/(); }
    //@ end_lifetime(k);
}

// A ghost command in the middle of the statement (between the expression and its `;`) is inside the scope.
unsafe fn ghost_inside(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    needs_token/*@::<'k>@*/() /*@ assert [_]lifetime_token(k); @*/;
    //@ end_lifetime(k);
}

// Two statement scopes in a row.
unsafe fn two_scopes()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    needs_token/*@::<'k>@*/();
    //@ let_lft 'j = k;
    needs_token/*@::<'j>@*/();
    //@ end_lifetime(k);
}

// ---- Should fail (attack plan, Part A) ----

// 1. 'k used in the statement after the scoped one.
unsafe fn attack1()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    nop();
    needs_token/*@::<'k>@*/(); //~should_fail
    //@ end_lifetime(k);
}

// 2. end_lifetime inside the scope: half of the token is held back.
unsafe fn attack2()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    needs_token/*@::<'k>@*/() /*@ end_lifetime(k); @*/; //~should_fail
}

// 2b. The same inside a block-like statement.
unsafe fn attack2b(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if b {
        //@ end_lifetime(k); //~should_fail
    }
    //@ leak lifetime_token(k);
}

// 3. A chunk whose type mentions 'k is dropped at the end of the scope; it cannot be used after.
unsafe fn attack3(b: bool)
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    if b { /*@ close tok::<D<'k>>(); @*/ nop(); } else { /*@ close tok::<D<'k>>(); @*/ nop(); }
    //@ open tok(); //~should_fail
    //@ end_lifetime(k);
}

// 4. A lifetime that has ended cannot be named: the scope needs a part of its token.
unsafe fn attack4()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ end_lifetime(k);
    nop();
    //@ let_lft 'k = k; //~should_fail
    nop();
}

// 5. In a loop, 'k is 'static in the first iteration and k2 in the second (as let_lft_loop.rs, with a statement scope).
unsafe fn attack5()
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

// 6. The lifetime must be given by a pure expression.
unsafe fn attack6()
//@ req true;
//@ ens true;
{
    nop();
    //@ let_lft 'k = begin_lifetime(); //~should_fail
    nop();
}

fn main() {}
