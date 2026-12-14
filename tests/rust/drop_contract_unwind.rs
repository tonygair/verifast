// A struct whose `drop` has a contract of its own is dropped by a call of that `drop`, also when paths after a panic are checked: on the
// normal path and in the clean-up after a panic. If the drop itself panics, its `on_unwind_ens` holds, and control goes to the clean-up of
// what is left; if that happens during clean-up, the program aborts. See also drop_explicit_spec.rs (with -ignore_unwind_paths).

// Can panic. Then *q is 2.
unsafe fn step(q: *mut i32)
//@ req *q |-> _;
//@ ens *q |-> 1;
//@ on_unwind_ens *q |-> 2;
{
    *q = 1;
}

// Can panic. Then *q is lost.
unsafe fn step_and_lose(q: *mut i32)
//@ req *q |-> _;
//@ ens *q |-> 1;
//@ on_unwind_ens true;
{
    *q = 1;
}

// A guard whose drop can't panic

struct Fill { p: *mut i32 }

//@ pred <Fill>.own(t, g) = *g.p |-> _;

impl Drop for Fill {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Fill_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens false;
    //@ safety_proof { open <Fill>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { *self.p = 7; }
    }
}

// A guard whose drop can panic. Then the place holds 8.

struct Loud { p: *mut i32 }

//@ pred <Loud>.own(t, g) = *g.p |-> _;

unsafe fn set_loudly(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 7;
//@ on_unwind_ens *p |-> 8;
{
    *p = 7;
}

impl Drop for Loud {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.p |-> _;
    //@ ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Loud_padding(self) &*& *g.p |-> 7;
    //@ on_unwind_ens thread_token(t) &*& (*self).p |-> g.p &*& struct_Loud_padding(self) &*& *g.p |-> 8;
    //@ safety_proof { open <Loud>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { set_loudly(self.p); }
    }
}

// One guard, and nothing that can panic

unsafe fn fill(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens false;
{
    let g = Fill { p };
}

unsafe fn fill_mut(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> ?v &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> v &*& *q |-> 7;
//@ on_unwind_ens false;
{
    let mut g = Fill { p };
    g.p = q;
}

unsafe fn fill_wrong(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 6; //~should_fail
//@ on_unwind_ens false;
{
    let g = Fill { p };
}

unsafe fn fill_normal_probe(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> _;
//@ on_unwind_ens false;
{
    {
        let g = Fill { p };
    }
    //@ assert false; //~should_fail
}

// A drop after a panic

unsafe fn after_panic(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 2;
{
    let g = Fill { p };
    step(q);
}

unsafe fn after_panic_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 2; //~should_fail
{
    let g = Fill { p };
    step(q);
}

unsafe fn after_panic_probe(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens false; //~should_fail
{
    let g = Fill { p };
    step(q);
}

unsafe fn after_panic_normal_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> 1; //~should_fail
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 2;
{
    let g = Fill { p };
    step(q);
}

// The guard is dropped before the place is lost. See drop_contract_unwind_lost.rs for a drop after that.
unsafe fn lost_after_drop(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> 4;
//@ ens thread_token(t) &*& *p |-> 1 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *q |-> 4;
{
    {
        let g = Fill { p };
    }
    step_and_lose(p);
    *q = 1;
}

// A drop that can panic

unsafe fn loud(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8;
{
    let g = Loud { p };
}

unsafe fn loud_mut(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8;
{
    let mut g = Loud { p };
    g.p = p;
}

unsafe fn loud_unwind_probe(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens false; //~should_fail
{
    let g = Loud { p };
}

unsafe fn loud_unwind_wrong(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7; //~should_fail
{
    let g = Loud { p };
}

unsafe fn loud_normal_wrong(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 8; //~should_fail
//@ on_unwind_ens thread_token(t) &*& *p |-> 8;
{
    let g = Loud { p };
}

// After a drop that panics, the code after the drop does not run.
unsafe fn loud_then_more(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> 0;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 3;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8 &*& *q |-> 0;
{
    {
        let g = Loud { p };
    }
    *q = 3;
}

unsafe fn loud_then_more_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> 0;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 3;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8 &*& *q |-> 3; //~should_fail
{
    {
        let g = Loud { p };
    }
    *q = 3;
}

// Two panics: the second one, in a drop during clean-up, aborts. So after a panic, either `step` has panicked and *p is 7, or the drop has.
unsafe fn loud_after_panic(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 2 || v == 8 && w == 1;
{
    let g = Loud { p };
    step(q);
}

unsafe fn loud_after_panic_first_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 8 && w == 1; //~should_fail
{
    let g = Loud { p };
    step(q);
}

unsafe fn loud_after_panic_second_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 2; //~should_fail
{
    let g = Loud { p };
    step(q);
}

// Two guards in one scope. The last one is dropped first. If that panics, the other one is still dropped.

unsafe fn two(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 8;
{
    let a = Fill { p };
    let b = Loud { p: q };
}

unsafe fn two_other_not_dropped(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 8; //~should_fail
{
    let a = Fill { p };
    let b = Loud { p: q };
}

// Both can panic, but only one panic gets out.
unsafe fn two_loud(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 8 || v == 8 && w == 7;
{
    let a = Loud { p };
    let b = Loud { p: q };
}

unsafe fn two_loud_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 8; //~should_fail
{
    let a = Loud { p };
    let b = Loud { p: q };
}

// A guard that is moved away, always or sometimes

unsafe fn moved(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 2;
{
    let g = Fill { p };
    std::mem::forget(g);
    step(q);
}

unsafe fn moved_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 2; //~should_fail
{
    let g = Fill { p };
    std::mem::forget(g);
    step(q);
}

unsafe fn sometimes_moved(b: bool, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> if b { 5 } else { 7 } &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> if b { 5 } else { 7 } &*& *q |-> 2;
{
    let g = Fill { p };
    if b {
        std::mem::forget(g);
    }
    step(q);
}

unsafe fn sometimes_moved_wrong(b: bool, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> if b { 5 } else { 7 } &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 2; //~should_fail
{
    let g = Fill { p };
    if b {
        std::mem::forget(g);
    }
    step(q);
}

unsafe fn sometimes_initialized(b: bool, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> if b { 7 } else { 5 } &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> if b { 7 } else { 5 } &*& *q |-> 2;
{
    let g;
    if b {
        g = Fill { p };
    }
    step(q);
}

// The callee drops its parameter.
unsafe fn take(g: Fill, q: *mut i32)
//@ req thread_token(?t) &*& *g.p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *g.p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *g.p |-> 7 &*& *q |-> 2;
{
    step(q);
}

// An assignment drops the old value. If that drop panics, the new value is still assigned, and dropped.
unsafe fn replaced(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 8 && w == 7 || v == 7 && w == 8;
{
    let mut g = Loud { p };
    g = Loud { p: q };
}

unsafe fn replaced_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> 5;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 8 && w == 5 || v == 7 && w == 8; //~should_fail
{
    let mut g = Loud { p };
    g = Loud { p: q };
}

// A guard in a loop

unsafe fn in_loop(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 2 || v == 8 && w == 1;
{
    let mut i = 0;
    loop {
        //@ inv thread_token(t) &*& *p |-> _ &*& *q |-> _ &*& [1/2]g |-> _ &*& 0 <= i &*& i <= 3;
        let g = Loud { p };
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

unsafe fn in_loop_step_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 8 && w == 1; //~should_fail
{
    let mut i = 0;
    loop {
        //@ inv thread_token(t) &*& *p |-> _ &*& *q |-> _ &*& [1/2]g |-> _ &*& 0 <= i &*& i <= 3;
        let g = Loud { p };
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

unsafe fn in_loop_drop_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 2; //~should_fail
{
    let mut i = 0;
    loop {
        //@ inv thread_token(t) &*& *p |-> _ &*& *q |-> _ &*& [1/2]g |-> _ &*& 0 <= i &*& i <= 3;
        let g = Loud { p };
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

// A guard around a loop
unsafe fn around_loop(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 7 &*& *q |-> 2;
{
    let g = Fill { p };
    let mut i = 0;
    loop {
        //@ inv *q |-> _ &*& 0 <= i &*& i <= 3;
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

unsafe fn around_loop_wrong(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 2; //~should_fail
{
    let g = Fill { p };
    let mut i = 0;
    loop {
        //@ inv *q |-> _ &*& 0 <= i &*& i <= 3;
        step(q);
        if i == 3 { break; }
        i += 1;
    }
}

// Loops with a loop spec, as in loop_spec_unwind.rs

unsafe fn in_for(a: usize, b: usize, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 7 &*& *q |-> 1;
//@ ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 1 || v == 7 && w == 2 || v == 8 && w == 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> ?v &*& *q |-> ?w &*& v == 7 && w == 1 || v == 7 && w == 2 || v == 8 && w == 1;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& [1/2]g |-> _ &*& *p |-> 7 &*& *q |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& [1/2]g |-> _ &*& *p |-> ?v &*& *q |-> ?w &*&
            v == 7 && w == 1 || v == 7 && w == 2 || v == 8 && w == 1;
        @*/
        let g = Loud { p };
        step(q);
    }
}

unsafe fn in_for_drop_wrong(a: usize, b: usize, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 7 &*& *q |-> 1;
//@ ens thread_token(t) &*& *p |-> _ &*& *q |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _ &*& *q |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& [1/2]g |-> _ &*& *p |-> 7 &*& *q |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& [1/2]g |-> _ &*& *p |-> ?v &*& *q |-> ?w &*&
            v == 7 && w == 1 || v == 7 && w == 2; //~should_fail
        @*/
        let g = Loud { p };
        step(q);
    }
}

unsafe fn in_for_step_wrong(a: usize, b: usize, p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> 7 &*& *q |-> 1;
//@ ens thread_token(t) &*& *p |-> _ &*& *q |-> _;
//@ on_unwind_ens thread_token(t) &*& *p |-> _ &*& *q |-> _;
{
    for _x in [a, b] {
        /*@
        req thread_token(t) &*& iter |-> ?it &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*& [1/2]g |-> _ &*& *p |-> 7 &*& *q |-> 1;
        ens thread_token(t) &*& iter |-> _ &*& [1/2]g |-> _ &*& *p |-> ?v &*& *q |-> ?w &*&
            v == 7 && w == 1 || v == 8 && w == 1; //~should_fail
        @*/
        let g = Loud { p };
        step(q);
    }
}

// A panic does not leave an `extern "C"` fn: it aborts.

unsafe extern "C" fn no_unwind(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *p |-> 7 &*& *q |-> 1;
//@ on_unwind_ens false;
{
    let g = Loud { p };
    step(q);
}

unsafe extern "C" fn no_unwind_probe(p: *mut i32, q: *mut i32)
//@ req thread_token(?t) &*& *p |-> _ &*& *q |-> _;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    let g = Loud { p };
    step(q);
}

// A field of a value that is partly moved away

struct Pair { a: Fill, b: Fill }

unsafe fn partly_moved(p: *mut i32, q: *mut i32, r: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> _ &*& *r |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> 7 &*& *r |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 7 &*& *r |-> 2;
{
    let pair = Pair { a: Fill { p }, b: Fill { p: q } };
    std::mem::forget(pair.a);
    step(r);
}

unsafe fn partly_moved_wrong(p: *mut i32, q: *mut i32, r: *mut i32)
//@ req thread_token(?t) &*& *p |-> 5 &*& *q |-> 5 &*& *r |-> _;
//@ ens thread_token(t) &*& *p |-> 5 &*& *q |-> 7 &*& *r |-> 1;
//@ on_unwind_ens thread_token(t) &*& *p |-> 5 &*& *q |-> 5 &*& *r |-> 2; //~should_fail
{
    let pair = Pair { a: Fill { p }, b: Fill { p: q } };
    std::mem::forget(pair.a);
    step(r);
}

// A generic guard, like CopyOnDrop in core::slice::sort

struct Put<T> { value: *const T, place: *mut T }

//@ pred<T> <Put<T>>.own(t, g) = *g.value |-> ?v &*& *g.place |-> _;

impl<T> Drop for Put<T> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& *self |-> ?g &*& *g.value |-> ?v &*& *g.place |-> _;
    /*@
    ens thread_token(t) &*& (*self).value |-> g.value &*& (*self).place |-> g.place &*& struct_Put_padding(self) &*&
        *g.value |-> v &*& *g.place |-> v;
    @*/
    //@ on_unwind_ens false;
    //@ safety_proof { open <Put<T>>.own(_t, _v); call(); }
    {
        //@ open_points_to(self);
        unsafe { std::ptr::write(self.place, std::ptr::read(self.value)); }
    }
}

unsafe fn put<T>(value: *const T, place: *mut T, q: *mut i32)
//@ req thread_token(?t) &*& *value |-> ?v &*& *place |-> _ &*& *q |-> _;
//@ ens thread_token(t) &*& *value |-> v &*& *place |-> v &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *value |-> v &*& *place |-> v &*& *q |-> 2;
{
    let g = Put { value, place };
    step(q);
}

unsafe fn put_wrong<T>(value: *const T, place: *mut T, q: *mut i32)
//@ req thread_token(?t) &*& *value |-> ?v &*& *place |-> ?w &*& *q |-> _;
//@ ens thread_token(t) &*& *value |-> v &*& *place |-> v &*& *q |-> 1;
//@ on_unwind_ens thread_token(t) &*& *value |-> v &*& *place |-> w &*& *q |-> 2; //~should_fail
{
    let g = Put { value, place };
    step(q);
}

fn main() {}
