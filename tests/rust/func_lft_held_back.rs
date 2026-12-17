// SOUNDNESS (G412): a function's body may assume that its lifetime parameters outlive the call. A caller has the whole token of its function lifetime,
// and a call can get that lifetime as a lifetime argument. So a part of the token is held back during each call: else the callee could end it.

#![allow(dead_code)]

/*@

pred False() = false;

pred tok(k: lifetime_t) = lifetime_token(k);

pred part_tok(k: lifetime_t;) = lifetime_token(k);

pred half_tok(k: lifetime_t;) = [1/2]lifetime_token(k);

@*/

// Verified, because nobody can call it with a lifetime that outlives the call
unsafe fn ends_it<'a>()
//@ req lifetime_token('a);
//@ ens false;
{
    //@ end_lifetime('a);
    //@ let q1 = lifetime_token_trade(func_lft, 1/2, 'a);
    //@ full_borrow_fake('a, False);
    //@ open_full_borrow(q1, 'a, False);
    //@ open False();
}

// Nothing determines 'a, so VeriFast chooses the function lifetime.
unsafe fn whole<'b>()
//@ req true;
//@ ens false;
{
    ends_it(); //~should_fail
}

// The callee asks for a part, but learns that it is not the whole, because it could have ended 'a.
unsafe fn less_than_one<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a) &*& q < 1;
{
    //@ lifetime_token_inv('a);
    /*@
    if q == 1 {
        end_lifetime('a);
        let q1 = lifetime_token_trade(func_lft, 1/2, 'a);
        full_borrow_fake('a, False);
        open_full_borrow(q1, 'a, False);
        open False();
    }
    @*/
}

unsafe fn part<'b>()
//@ req true;
//@ ens true;
{
    less_than_one();
    //@ assert false; //~should_fail
}

unsafe fn ends_arg<'a>(r: &'a u8)
//@ req lifetime_token('a);
//@ ens false;
{
    //@ end_lifetime('a);
    //@ let q1 = lifetime_token_trade(func_lft, 1/2, 'a);
    //@ full_borrow_fake('a, False);
    //@ open_full_borrow(q1, 'a, False);
    //@ open False();
}

// The same for the lifetime of a reference that is an argument
unsafe fn for_reference<'b>(p: *const u8)
//@ req true;
//@ ens false;
{
    ends_arg(&*p); //~should_fail
}

// Named in ghost code: the block of `let_lft` holds back a part too.
unsafe fn named<'b>()
//@ req true;
//@ ens false;
{
    //@ let_lft 'k = func_lft;
    ends_it/*@::<'k>@*/(); //~should_fail
}

// For a trait's function, VeriFast chooses only lifetimes with a name like this one, which rustc gives to those that are left out.
unsafe trait Ends {
    unsafe fn ends<'__a>(&'__a self);
    //@ req lifetime_token('__a);
    //@ ens false;
}

unsafe fn through_trait<'b, T: Ends>(p: *const T)
//@ req true;
//@ ens false;
{
    (*p).ends(); //~should_fail
}

// The callee gets the whole token in two parts.
unsafe fn ends_parts<'a>()
//@ req [?b]part_tok('a) &*& [1 - b]lifetime_token('a);
//@ ens false;
{
    //@ open [b]part_tok('a);
    //@ end_lifetime('a);
    //@ let q1 = lifetime_token_trade(func_lft, 1/2, 'a);
    //@ full_borrow_fake('a, False);
    //@ open_full_borrow(q1, 'a, False);
    //@ open False();
}

// A dummy fraction does not show that a part of this token was leaked: this one comes from the token of another lifetime.
unsafe fn dummy_from_elsewhere<'b>()
//@ req true;
//@ ens false;
{
    //@ let k = begin_lifetime();
    //@ leak lifetime_token(k);
    //@ assert [?d]lifetime_token(k);
    //@ lifetime_token_inv(k);
    //@ close [d]half_tok(func_lft);
    //@ close [1 - d/2]part_tok(func_lft);
    //@ open [d]half_tok(func_lft);
    ends_parts(); //~should_fail
}

// The same split, for a callee that gets only one of the parts
unsafe fn good_dummy<'b>()
//@ req true;
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ leak lifetime_token(k);
    //@ assert [?d]lifetime_token(k);
    //@ lifetime_token_inv(k);
    //@ close [d]half_tok(func_lft);
    //@ close [1 - d/2]part_tok(func_lft);
    //@ open [d]half_tok(func_lft);
    less_than_one();
    //@ open [1 - d/2]part_tok(func_lft);
}

// The body may assume that the lifetimes in T outlive the call too.
unsafe fn not_in_type<T>(x: *const T)
//@ req tok(?k);
//@ ens tok(k) &*& k != lft_of_type::<T>();
{
    /*@
    if k == lft_of_type::<T>() {
        open tok(k);
        end_lifetime(k);
        let q1 = lifetime_token_trade(func_lft, 1/2, k);
        full_borrow_fake(k, False);
        open_full_borrow(q1, k, False);
        open False();
    }
    @*/
}

// Loops can keep the whole token in their invariant: each call gives back what was held back.
unsafe fn good<'b>()
//@ req true;
//@ ens true;
{
    //@ assert lifetime_token(func_lft);
    less_than_one();
    let mut i = 0;
    loop {
        //@ inv lifetime_token(func_lft) &*& 0 <= i &*& i <= 2;
        if i == 2 { break; }
        less_than_one();
        less_than_one();
        i += 1;
    }
    //@ assert lifetime_token(func_lft);
}

// A callee without type parameters assumes nothing, so it can still get a predicate that has the whole token.
unsafe fn plain(b: bool)
//@ req tok(?k);
//@ ens tok(k);
{}

unsafe fn good_plain<'b>()
//@ req true;
//@ ens true;
{
    //@ close tok(func_lft);
    plain(true);
    //@ open tok(func_lft);
}

// Without any part of the token, a call is still fine if its type arguments do not mention the function lifetime.
unsafe fn good_other_type<'b>(x: *const u8)
//@ req true;
//@ ens true;
{
    //@ close tok(func_lft);
    not_in_type(x);
    //@ open tok(func_lft);
}

// Such a call can get the whole token.
unsafe fn lends<T>(x: *const T)
//@ req lifetime_token(?k);
//@ ens lifetime_token(k);
{}

unsafe fn good_lends<'b>(x: *const u8)
//@ req true;
//@ ens true;
{
    lends(x);
}

// The lifetime in this type is not known, so it could still become the function lifetime.
unsafe fn lends_unknown<'b>(x: *const u8)
//@ req true;
//@ ens true;
{
    let r = &*x;
    lends(&raw const r); //~should_fail
}

fn main() {}
