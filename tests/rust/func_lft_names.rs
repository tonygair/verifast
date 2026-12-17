// SOUNDNESS (G356): a call can choose the caller's function lifetime for a lifetime parameter that nothing else determines. VeriFast looked for it as
// the first variable whose name starts with func_lft, and called it '__vf_func_lft in types. But a proof can use these names too.

#![allow(dead_code)]

/*@

pred False() = false;

pred isl<'a>(k: lifetime_t) = k == 'a;

pred pr(a: lifetime_t, b: lifetime_t) = true;

@*/

unsafe fn mk<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& isl::<'a>('a);
{
    //@ close isl::<'a>('a);
}

unsafe fn get<'a>()
//@ req [?q]lifetime_token('a) &*& isl::<'a>(?k);
//@ ens [q]lifetime_token('a) &*& pr(k, 'a) &*& k == 'a;
{
    //@ open isl::<'a>(k);
    //@ close pr(k, 'a);
}

// The first variable whose name starts with func_lft was another one at each call.
unsafe fn ghost_variable()
//@ req true;
//@ ens false;
{
    //@ let func_lft_k1 = begin_lifetime();
    mk(); //~should_fail
    //@ let func_lft_k2 = begin_lifetime();
    get();
    //@ open pr(?a, ?b);
    //@ assert a == func_lft_k1;
    //@ assert b == func_lft_k2;
    //@ assert func_lft_k1 == func_lft_k2;
    //@ end_lifetime(func_lft_k1);
    //@ full_borrow_fake(func_lft_k2, False);
    //@ open_full_borrow(1, func_lft_k2, False);
    //@ open False();
}

// The same in a function that has a function lifetime
unsafe fn ghost_variable_2<'b>()
//@ req true;
//@ ens true;
{
    //@ let func_lft_k1 = begin_lifetime();
    mk();
    //@ assert isl(?k);
    //@ assert k == func_lft_k1; //~should_fail
}

// The function's own lifetime parameter had the name of the function lifetime.
unsafe fn lifetime_param<'__vf_func_lft>()
//@ req '__vf_func_lft == 'static;
//@ ens false;
{
    //@ close isl::<'__vf_func_lft>('__vf_func_lft);
    get(); //~should_fail
    //@ open pr(?a, ?b);
    //@ assert 'static == func_lft;
    //@ end_lifetime(func_lft);
    //@ produce_lifetime_token_static();
    //@ assert [?q]lifetime_token('static);
    //@ full_borrow_fake('static, False);
    //@ open_full_borrow(q, 'static, False);
    //@ open False();
}

// The function lifetime is still found, whatever names the proof uses, and ghost code can still call it func_lft.
unsafe fn good<'__vf_func_lft>()
//@ req true;
//@ ens true;
{
    //@ let func_lft_k1 = begin_lifetime();
    mk();
    //@ let func_lft_k2 = begin_lifetime();
    get();
    //@ open pr(?a, ?b);
    //@ assert a == func_lft &*& b == func_lft;
    //@ end_lifetime(func_lft_k1);
    //@ end_lifetime(func_lft_k2);
    //@ leak [_]lifetime_dead_token(func_lft_k1) &*& [_]lifetime_dead_token(func_lft_k2);
}

unsafe fn good_loop<'b>()
//@ req true;
//@ ens true;
{
    //@ let func_lft_k1 = begin_lifetime();
    let mut i = 0;
    loop {
        //@ inv lifetime_token(func_lft_k1) &*& 0 <= i &*& i <= 2;
        if i == 2 { break; }
        mk();
        get();
        //@ open pr(?a, ?b);
        //@ assert a == func_lft;
        i += 1;
    }
    //@ end_lifetime(func_lft_k1);
    //@ leak [_]lifetime_dead_token(func_lft_k1);
}

fn main() {}
