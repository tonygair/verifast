// A `for` loop over an array by value. The specs in std/lib.rsspec are impls for std::array::IntoIter<usize, 2>, so they need
// const generic arguments in .rsspec impls; such an argument matches only an equal usize constant.

/*@
fix sum(xs: list<usize>) -> i32 {
    match xs { nil => 0, cons(x, xs0) => x + sum(xs0) }
}

fix all_le(xs: list<usize>, b: usize) -> bool {
    match xs { nil => true, cons(x, xs0) => 0 <= x && x <= b && all_le(xs0, b) }
}
@*/

unsafe fn sum2(a: usize, b: usize) -> usize
//@ req thread_token(?t) &*& a <= 1000 &*& b <= 1000;
//@ ens thread_token(t) &*& result == a + b;
{
    let mut s: usize = 0;
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*&
            0 <= s &*& s <= 1000 * (2 - length(std::array::IntoIter_rest(it))) &*&
            length(std::array::IntoIter_rest(it)) <= 2 &*& all_le(std::array::IntoIter_rest(it), 1000) == true;
        ens thread_token(t) &*& iter |-> _ &*&
            s == old_s + sum(std::array::IntoIter_rest(it));
        @*/
        //@ match std::array::IntoIter_rest(it) { nil => {} cons(y, ys) => {} }
        s += x;
    }
    s
}

unsafe fn wrong_order(a: usize, b: usize)
//@ req thread_token(?t) &*& a != b;
//@ ens thread_token(t);
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*&
            std::array::IntoIter_rest(it) == cons(b, cons(a, nil)); //~should_fail
        ens thread_token(t) &*& iter |-> _;
        @*/
    }
}

unsafe fn no_iterations(a: usize, b: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
        //@ assert false; //~should_fail
    }
}

// There is no spec for another length: the one for 2 is not used.
unsafe fn other_length(a: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    for _x in [a, a, a] { //~should_fail
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 3>>.own(t, it);
        ens thread_token(t) &*& iter |-> _;
        @*/
    }
}

fn main() {}
