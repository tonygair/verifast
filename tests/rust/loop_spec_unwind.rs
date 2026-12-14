// Panics in a `for` or `while let` loop with a loop spec, if what the loop has to drop is dropped both after a panic in the loop's body and
// after one in the code that runs before it (the iterator's `next`, or the condition). rustc gives both the same cleanup block, and places it
// at the closing brace of the body. VeriFast crashed on it ("a secondary entry point"). Each path is checked: a claim that is false on
// only one of them is refused.

struct Guard { n: usize }

//@ pred <Guard>.own(t, g) = g.n == 5;

impl Drop for Guard {
    fn drop<'a>(&'a mut self)
    {
        //@ open Guard_full_borrow_content(_t, self)();
        //@ open Guard_own(_t, _);
    }
}

unsafe fn guard() -> Guard
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <Guard>.own(t, result);
//@ on_unwind_ens false;
{
    let g = Guard { n: 5 };
    //@ close <Guard>.own(t, g);
    g
}

impl Guard {

    // Can panic. Then *p is 3.
    unsafe fn get<'a>(&'a mut self, i: usize, p: *mut i32) -> Option<usize>
    //@ req *p |-> ?v;
    //@ ens *p |-> v &*& result == if i < 2 { std::option::Option::Some(i) } else { std::option::Option::None };
    //@ on_unwind_ens *p |-> 3;
    {
        if i < 2 { Some(i) } else { None }
    }

    // Can't panic.
    unsafe fn get_safely<'a>(&'a mut self, i: usize) -> Option<usize>
    //@ req true;
    //@ ens result == if i < 2 { std::option::Option::Some(i) } else { std::option::Option::None };
    //@ on_unwind_ens false;
    {
        if i < 2 { Some(i) } else { None }
    }

}

// Can panic. Then *p is 2.
unsafe fn step(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 1;
//@ on_unwind_ens *p |-> 2;
{
    *p = 1;
}

// `for` over an iterator that has to be dropped

unsafe fn for_body(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> ?v &*& v == 1 || v == 2;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& v == 1 || v == 2;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> ?v &*& v == 1 || v == 2;
        @*/
        step(p);
    }
}

unsafe fn for_body_normal_exit(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> ?v &*& v == 2; //~should_fail
        @*/
        step(p);
    }
}

unsafe fn for_body_unwind(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> ?v &*& v == 1; //~should_fail
        @*/
        step(p);
    }
}

unsafe fn for_after_loop_probe(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        step(p);
    }
    //@ assert false; //~should_fail
}

unsafe fn for_unwind_probe(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        step(p);
    }
}

// The shared cleanup block drops the iterator. It can't if the body has lost it.
unsafe fn for_cleanup_needs_iterator(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        //@ leak <std::array::IntoIter<usize, 2>>.own(t, _);
        step(p);
        if *p == 1 { std::process::abort(); } // Always, so only the panic gets to the drop.
    } //~should_fail
}

// A loop in a loop, as in small_sort_general_with_scratch
unsafe fn for_nested(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> ?v &*& v == 1 || v == 2;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& v == 1 || v == 2;
{
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& iter_1 |-?-> _ &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> ?v &*& v == 1 || v == 2;
        ens thread_token(t) &*& iter |-> _ &*& iter_1 |-?-> _ &*& *p |-> ?w &*& w == 1 || w == 2;
        @*/
        for _y in 0..x {
            /*@
            req iter_1 |-> ?r &*& *p |-> ?v1 &*& v1 == 1 || v1 == 2;
            ens iter_1 |-> _ &*& *p |-> ?w1 &*& w1 == 1 || w1 == 2;
            @*/
            step(p);
        }
    }
}

unsafe fn for_nested_unwind(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    for x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& iter_1 |-?-> _ &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& iter_1 |-?-> _ &*& *p |-> _;
        @*/
        for _y in 0..x {
            /*@
            req iter_1 |-> ?r &*& *p |-> _;
            ens iter_1 |-> _ &*& *p |-> _;
            @*/
            step(p);
        }
    }
}

// `while let` with a guard in the condition, which lives until the end of the body. The condition and the body can both panic.

unsafe fn while_let(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
{
    let mut i = 0;
    while let Some(j) = guard().get(i, p) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
        @*/
        step(p);
        i = j + 1;
    }
}

unsafe fn while_let_condition_unwind(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let mut i = 0;
    while let Some(j) = guard().get(i, p) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 2; //~should_fail
        @*/
        step(p);
        i = j + 1;
    }
}

unsafe fn while_let_body_unwind(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let mut i = 0;
    while let Some(j) = guard().get(i, p) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> ?v &*& v == 1 || v == 3; //~should_fail
        @*/
        step(p);
        i = j + 1;
    }
}

// Only the condition can panic.
unsafe fn while_let_condition_unwind_probe(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    let mut i = 0;
    while let Some(j) = guard().get(i, p) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> _;
        @*/
        i = j + 1;
    }
}

// Only the body can panic.
unsafe fn while_let_body_unwind_probe(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    let mut i = 0;
    while let Some(j) = guard().get_safely(i) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> _;
        @*/
        step(p);
        i = j + 1;
    }
}

// Neither can panic.
unsafe fn while_let_no_unwind(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 1;
{
    let mut i = 0;
    while let Some(j) = guard().get_safely(i) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> 1;
        @*/
        i = j + 1;
    }
}

unsafe fn while_let_after_loop_probe(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let mut i = 0;
    while let Some(j) = guard().get(i, p) {
        /*@
        req thread_token(t) &*& *p |-> 1 &*& 0 <= i &*& i <= 2;
        ens thread_token(t) &*& *p |-> _;
        @*/
        step(p);
        i = j + 1;
    }
    //@ assert false; //~should_fail
}

// A guard around the loop, and panics before and after it

unsafe fn around(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let _g = guard();
    step(p);
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        step(p);
    }
    step(p);
}

// The guard can't be dropped after a panic before the loop.
unsafe fn around_lost_before(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let g = guard();
    //@ leak <Guard>.own(t, _);
    step(p);
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
    }
    std::process::abort();
} //~should_fail

// The guard can't be dropped after a panic in the loop.
unsafe fn around_lost_in_loop(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let g = guard();
    //@ leak <Guard>.own(t, _);
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        step(p);
    }
    std::process::abort();
} //~should_fail

unsafe fn unwind_after_loop(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> 1;
//@ on_unwind_ens false; //~should_fail
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> 1;
        @*/
    }
    step(p);
}

unsafe fn unwind_before_loop(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> 1;
//@ on_unwind_ens false; //~should_fail
{
    step(p);
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> 1;
        @*/
    }
}

// Both loops have something to drop, so after a panic in the inner loop two shared cleanup blocks run.

unsafe fn nested_drops(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
{
    let mut i = 0;
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> ?v &*& 1 <= v &*& v <= 3;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> ?w &*& 1 <= w &*& w <= 3;
        @*/
        i = 0;
        while let Some(j) = guard().get(i, p) {
            /*@
            req thread_token(t) &*& *p |-> ?v1 &*& 1 <= v1 &*& v1 <= 3 &*& 0 <= i &*& i <= 2;
            ens thread_token(t) &*& *p |-> ?w1 &*& 1 <= w1 &*& w1 <= 3;
            @*/
            step(p);
            i = j + 1;
        }
    }
}

unsafe fn nested_drops_unwind(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false; //~should_fail
{
    let mut i = 0;
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        i = 0;
        while let Some(j) = guard().get_safely(i) {
            /*@
            req thread_token(t) &*& *p |-> _ &*& 0 <= i &*& i <= 2;
            ens thread_token(t) &*& *p |-> _;
            @*/
            step(p);
            i = j + 1;
        }
    }
}

// The outer loop's cleanup block can't drop the iterator after a panic in the inner loop.
unsafe fn nested_drops_lost(a: usize, b: usize, p: *mut i32)
//@ req thread_token(?t) &*& *p |-> 1;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _;
{
    let mut i = 0;
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& *p |-> _;
        ens thread_token(t) &*& iter |-> _ &*& *p |-> _;
        @*/
        i = 0;
        //@ leak <std::array::IntoIter<usize, 2>>.own(t, _);
        while let Some(j) = guard().get_safely(i) {
            /*@
            req thread_token(t) &*& *p |-> _ &*& 0 <= i &*& i <= 2;
            ens thread_token(t) &*& *p |-> _;
            @*/
            step(p);
            i = j + 1;
        }
        if i < 5 || i >= 5 { std::process::abort(); } // Always, so only the panic gets to the drop.
    } //~should_fail
}

fn main() {}
