// G320 (found in the attack of round 23). A local lemma's own function lifetime has one name in types, 'func_lft@fnN, but is another lifetime in each call of the lemma. A chunk for p, whose type
// is unknown, is hidden in a chunk of a local predicate, which has no type arguments. M0 makes it. In M1, and in M2 (called by M1), p's type is
// D<'func_lft@fnN>. So the function lifetimes of these two calls are taken to be equal, and there are two full tokens of one lifetime.
#![allow(dead_code)]
use std::marker::PhantomData;
pub struct D<'a> { x: i32, m: PhantomData<*mut &'a u8> }
/*@
inductive mode = M0 | M1(mode) | M2;
pred<'a> <D<'a>>.own(t, v) = lifetime_token('a);
pred tp<T>(p: *T, t: *_) = t == typeid(T);
lem mk<'b, T>(p: *T) -> *_
    req [?q]lifetime_token('b);
    ens [q]lifetime_token('b) &*& tp::<T>(p, result);
{
    close tp::<T>(p, typeid(T));
    return typeid(T);
}
lem get<'a>(t: *_)
    req [?q]lifetime_token('a) &*& [1/2]tp::<D<'a>>(?p, t);
    ens [q]lifetime_token('a) &*& t == typeid(D<'a>);
{
    open [1/2]tp::<D<'a>>(p, t);
}
lem conv<T, U>()
    req typeid(T) == typeid(U) &*& (<T>.own)(?t, ?v);
    ens (<U>.own)(t, ?w);
{
}
lem fin<'o, 'f>(t: *_)
    req lifetime_token('o) &*& t == typeid(D<'o>) &*& lifetime_token('f) &*& [1/2]tp::<D<'f>>(?p, t);
    ens lifetime_token('f) &*& false;
{
    open [1/2]tp::<D<'f>>(p, t);
    close D_own::<'o>(currentThread, D::<'o> { x: 0 });
    conv::<D<'o>, D<'f>>();
    open D_own::<'f>(_, _);
    merge_fractions lifetime_token('f);
    lifetime_token_inv('f);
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
    let p: *mut D<'_> = std::ptr::null_mut();
    {
        /*@
        pred half(t: *_) = [1/2]tp(p, t);
        lem l<'z>(m: mode, t0: *_) -> *_
            req match m {
                M0 => true,
                M1(m2) => m2 == M2 &*& half(t0) &*& half(t0),
                M2 => lifetime_token('z) &*& t0 == typeid(D<'z>) &*& half(t0)
            };
            ens match m { M0 => half(result) &*& half(result), M1(m2) => false, M2 => false };
        {
            match m {
                M0 => {
                    let t = mk(p);
                    close half(t);
                    close half(t);
                    return t;
                }
                M1(m2) => {
                    open half(t0);
                    get(t0);
                    l(m2, t0);
                }
                M2 => {
                    open half(t0);
                    fin(t0); //~should_fail
                }
            }
        }
        @*/
        nop();
        //@ let t0 = l::<'static>(M0, typeid(i32));
        //@ l::<'static>(M1(M2), t0);
    }
}
fn main() {
    unsafe {
        boom();
        *(8 as *mut u8) = 1;
    }
}
