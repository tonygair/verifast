// The generic drop (std::ptr::drop_in_place), for types whose `drop` has no contract of its own, returns or unwinds, like any other call. VeriFast
// used to forget that it can unwind: it went on as if the drop had returned. Each false claim here is about the path after a panic in a drop.

// Can panic.
unsafe fn may_panic()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

// Can panic. Then *q is 2.
unsafe fn step(q: *mut i32)
//@ req *q |-> _;
//@ ens *q |-> 1;
//@ on_unwind_ens *q |-> 2;
{
    *q = 1;
}

// Its drop can panic.

struct Loud { n: i32 }

//@ pred <Loud>.own(t, g) = true;

impl Drop for Loud {
    fn drop<'a>(&'a mut self)
    {
        //@ open Loud_full_borrow_content(_t, self)();
        //@ open Loud_own(_t, _);
        unsafe { may_panic(); }
    }
}

unsafe fn one()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
}

unsafe fn one_probe()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
}

unsafe fn one_normal_probe()
//@ req thread_token(?t);
//@ ens false; //~should_fail
//@ on_unwind_ens thread_token(t);
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
}

unsafe fn one_mut_probe()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    let mut g = Loud { n: 0 };
    g.n = 1;
    //@ close <Loud>.own(t, g);
}

// After a drop that panics, the code after the drop does not run.

unsafe fn then_more(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> 0;
//@ ens thread_token(t) &*& *q |-> 3;
//@ on_unwind_ens thread_token(t) &*& *q |-> 0;
{
    {
        let g = Loud { n: 0 };
        //@ close <Loud>.own(t, g);
    }
    *q = 3;
}

unsafe fn then_more_wrong(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> 0;
//@ ens thread_token(t) &*& *q |-> 3;
//@ on_unwind_ens thread_token(t) &*& *q |-> 3; //~should_fail
{
    {
        let g = Loud { n: 0 };
        //@ close <Loud>.own(t, g);
    }
    *q = 3;
}

// A drop after a panic. A second panic, in the drop, aborts. So after a panic, `step` has panicked, or the drop on the normal path has.

unsafe fn after_panic(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> ?w &*& w == 1 || w == 2;
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
    step(q);
}

unsafe fn after_panic_drop_wrong(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> ?w &*& w == 2; //~should_fail
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
    step(q);
}

unsafe fn after_panic_step_wrong(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> ?w &*& w == 1; //~should_fail
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
    step(q);
}

// A second panic aborts, so this fn can't panic.
unsafe extern "C" fn no_unwind(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens false;
{
    let g = Loud { n: 0 };
    //@ close <Loud>.own(t, g);
    step(q);
}

// A generic T

unsafe fn param<T>(x: T)
//@ req thread_token(?t) &*& <T>.own(t, x);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
}

unsafe fn param_wrong<T>(x: T)
//@ req thread_token(?t) &*& <T>.own(t, x);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
}

unsafe fn param_assigned<T>(p: *mut T, x: T)
//@ req thread_token(?t) &*& *p |-> ?old &*& <T>.own(t, old);
//@ ens thread_token(t) &*& *p |-> x;
//@ on_unwind_ens thread_token(t) &*& *p |-> x;
{
    *p = x;
}

unsafe fn param_assigned_wrong<T>(p: *mut T, x: T)
//@ req thread_token(?t) &*& *p |-> ?old &*& <T>.own(t, old);
//@ ens thread_token(t) &*& *p |-> x;
//@ on_unwind_ens thread_token(t) &*& *p |-> old; //~should_fail
{
    *p = x;
}

// A type from another crate

unsafe fn foreign(x: Vec<i32>)
//@ req thread_token(?t) &*& <std::vec::Vec<i32, std::alloc::Global>>.own(t, x);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
}

unsafe fn foreign_wrong(x: Vec<i32>)
//@ req thread_token(?t) &*& <std::vec::Vec<i32, std::alloc::Global>>.own(t, x);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
}

// A type without a Drop impl, with a field that has to be dropped

struct Outer { n: i32, inner: Loud }

/*@

pred <Outer>.own(t, g) = <Loud>.own(t, g.inner);

lem Outer_drop()
    req Outer_own(?_t, ?_v);
    ens Loud_own(_t, _v.inner);
{
    open Outer_own(_t, _v);
}

lem Outer_send(t1: thread_id_t)
    req Outer_own(?t0, ?v);
    ens Outer_own(t1, v);
{
    open Outer_own(t0, v);
    open Loud_own(t0, v.inner);
    close Loud_own(t1, v.inner);
    close Outer_own(t1, v);
}

@*/

unsafe fn nested(g: Outer)
//@ req thread_token(?t) &*& <Outer>.own(t, g);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
}

unsafe fn nested_wrong(g: Outer)
//@ req thread_token(?t) &*& <Outer>.own(t, g);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
}

// In a loop

unsafe fn in_loop(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> ?w &*& w == 1 || w == 2;
{
    let mut i = 0;
    loop {
        //@ inv thread_token(t) &*& *q |-> _ &*& [1/2]g |-> _ &*& 0 <= i &*& i <= 3;
        let g = Loud { n: 0 };
        //@ close <Loud>.own(t, g);
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

unsafe fn in_loop_wrong(q: *mut i32)
//@ req thread_token(?t) &*& *q |-> _;
//@ ens thread_token(t) &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> ?w &*& w == 2; //~should_fail
{
    let mut i = 0;
    loop {
        //@ inv thread_token(t) &*& *q |-> _ &*& [1/2]g |-> _ &*& 0 <= i &*& i <= 3;
        let g = Loud { n: 0 };
        //@ close <Loud>.own(t, g);
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

// The iterator of `for x in [a, b]`. Dropping it can't panic, but no contract says so.

unsafe fn iterator(iter: std::array::IntoIter<usize, 2>)
//@ req thread_token(?t) &*& <std::array::IntoIter<usize, 2>>.own(t, iter);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
}

unsafe fn iterator_not_known(iter: std::array::IntoIter<usize, 2>)
//@ req thread_token(?t) &*& <std::array::IntoIter<usize, 2>>.own(t, iter);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
}

fn main() {}
