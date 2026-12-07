// A local lemma with type parameters of its own, whose contract mentions those of the fn around it. A call of such a lemma was an internal error.
#![allow(dead_code)]
use std::marker::PhantomData;
pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }
/*@
pred tp<T>(p: *T, t: *_) = t == typeid(T);
pred mark<T>(p: *T) = true;
pred two<T, U>(p: *T, q: *U) = true;
inductive mode = First(mode) | Second;
pred ow<T>(p: *T) = (<T>.own)(_, _);
pred<'a> <D<'a>>.own(t, v) = lifetime_token('a);
lem give<'a>()
    req lifetime_token('a) &*& mark::<D<'a>>(?p);
    ens ow::<D<'a>>(p);
{
    open mark::<D<'a>>(p);
    close D_own::<'a>(currentThread, D::<'a> { x: 0 });
    close ow::<D<'a>>(p);
}
lem see<'a>()
    req [?q]lifetime_token('a) &*& mark::<D<'a>>(?p);
    ens [q]lifetime_token('a);
{
    open mark::<D<'a>>(p);
}
lem take<'a>()
    req lifetime_token('a) &*& ow::<D<'a>>(?p);
    ens false;
{
    open ow::<D<'a>>(p);
    open D_own::<'a>(_, _);
    merge_fractions lifetime_token('a);
    lifetime_token_inv('a);
}
@*/
unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// The type parameter of the fn in req, in ens, in the type of a parameter and in the result type.
unsafe fn outer_type<T>(p: *mut T)
//@ req true;
//@ ens true;
{
    {
        /*@
        lem l<U>(q: *T, r: *U) -> *T
            req tp::<T>(q, ?t);
            ens two::<T, U>(q, r) &*& result == q &*& t == typeid(T);
        {
            open tp::<T>(q, t);
            close two::<T, U>(q, r);
            return q;
        }
        @*/
        nop();
        //@ close tp::<T>(p, typeid(T));
        //@ let p1 = l::<i32>(p, 0 as *i32);
        //@ open two::<T, i32>(p1, _);
    }
}

// The type argument is the type parameter of the fn; the lemma calls itself with another one.
unsafe fn recursive<T, V>(p: *mut T)
//@ req true;
//@ ens true;
{
    {
        /*@
        lem l<U>(m: mode, r: *U)
            req match m { First(m2) => m2 == Second, Second => true } &*& two::<T, U>(p, r);
            ens true;
        {
            open two::<T, U>(p, r);
            match m {
                First(m2) => {
                    close two::<T, V>(p, 0 as *V);
                    l::<V>(m2, 0 as *V);
                }
                Second => {}
            }
        }
        @*/
        nop();
        //@ close two::<T, T>(p, p);
        //@ l::<T>(First(Second), p);
    }
}

// A call from another local lemma, and a local lemma in a local lemma.
unsafe fn nested<T>(p: *mut T)
//@ req true;
//@ ens true;
{
    {
        /*@
        lem l1<'z>()
            req mark::<T>(p);
            ens true;
        {
            open mark::<T>(p);
        }
        lem l2<U>(q: *U)
            req mark::<T>(p) &*& mark::<U>(q);
            ens true;
        {
            l1::<'static>();
            {
                lem l3<'y>()
                    req mark::<U>(q);
                    ens mark::<T>(p);
                {
                    open mark::<U>(q);
                    close mark::<T>(p);
                }
                l3::<'static>();
            }
            l1::<'static>();
        }
        @*/
        nop();
        //@ close mark::<T>(p);
        //@ close mark::<i32>(0 as *i32);
        //@ l2::<i32>(0 as *i32);
    }
}

// The type argument does not replace the type parameter of the fn.
unsafe fn not_replaced<T>(p: *mut T)
//@ req true;
//@ ens false;
{
    {
        /*@
        lem m<U>(q: *U)
            req mark::<T>(p);
            ens true;
        {
            open mark::<T>(p);
        }
        @*/
        nop();
        //@ close mark::<i32>(p as *i32);
        //@ m::<i32>(0 as *i32); //~should_fail
    }
}

// The type of r, which is declared outside both lemmas, cannot become one with the 'u of one of them.
unsafe fn type_of_other_lemma<T>(p: *mut T)
//@ req true;
//@ ens true;
{
    let r: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l1<'z>()
            req mark(r) &*& mark::<T>(p); //~should_fail
            ens true;
        {
            leak mark(r) &*& mark::<T>(p);
        }
        lem l2<'u>() //~should_fail
            req mark::<T>(p);
            ens true;
        {
            close mark::<D<'u>>(r);
            l1::<'static>();
        }
        @*/
        nop();
    }
}

// The function lifetime of a lemma is another lifetime in each call. If the type of p could mention it, the second call would take the token of the first for its own.
unsafe fn function_lifetime()
//@ req true;
//@ ens false;
{
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l<'z>(m: mode) //~should_fail
            req match m { First(m2) => m2 == Second, Second => ow(p) };
            ens false;
        {
            match m {
                First(m2) => {
                    close mark(p); //~should_fail
                    give();
                    l::<'static>(m2);
                }
                Second => { take(); }
            }
        }
        @*/
        nop();
        //@ l::<'static>(First(Second));
    }
}

// The same for a lemma without type parameters of its own, in a fn with one.
unsafe fn function_lifetime_generic_fn<'q>()
//@ req true;
//@ ens false;
{
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l(m: mode) //~should_fail
            req match m { First(m2) => m2 == Second, Second => ow(p) };
            ens false;
        {
            match m {
                First(m2) => {
                    close mark(p); //~should_fail
                    give();
                    l(m2);
                }
                Second => { take(); }
            }
        }
        @*/
        nop();
        //@ l(First(Second));
    }
}

// Here nothing in the lemma itself fails.
unsafe fn function_lifetime_no_call()
//@ req true;
//@ ens true;
{
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        lem l<'z>() //~should_fail
            req mark(p);
            ens true;
        {
            see();
        }
        @*/
        nop();
    }
}

fn main() {}
