// T5, Approved 2026-12-15. On the path after a panic, the S of an `on_unwind` block is ordinary checked ghost code: what it cannot prove,
// write, name or produce is refused. Run without -ignore_unwind_paths.

struct A { n: u64, d: [u64; 4] }

unsafe fn fa(x: *mut A)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> v;
//@ on_unwind_ens thread_token(t) &*& *x |-> v;
{
    if (*x).n == 7 { panic!(); }
}

fn may_panic(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == n;
//@ on_unwind_ens thread_token(t);
{
    if n == 7 { panic!(); }
    n
}

// S cannot make the path after the panic disappear.
fn assert_false_after_call(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert false; } //~should_fail
    may_panic(n)
}

// The same at an `assert!`, a division-by-zero check and a drop.
unsafe fn assert_false_after_assert(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert false; } //~should_fail
    assert!(n != 7);
}

unsafe fn assert_false_after_division(n: u64, d: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert false; } //~should_fail
    let x = n / d;
    x
}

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

unsafe fn assert_false_after_drop(p: *mut i32)
//@ req thread_token(?t) &*& *p |-> _;
//@ ens thread_token(t) &*& *p |-> 7;
//@ on_unwind_ens thread_token(t) &*& *p |-> 8;
{
    {
        let g = Loud { p };
        //@ on_unwind { assert false; } //~should_fail
    }
}

// S cannot write a real local.
fn writes_real_local(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut x = 0;
    //@ on_unwind { x = 5; } //~should_fail
    let y = may_panic(n);
    x = y;
    x
}

// S cannot write real memory.
unsafe fn writes_real_memory(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut a = A { n, d: [0; 4] };
    //@ close_points_to(&a);
    //@ on_unwind { open_points_to(&a); a.n = 3; } //~should_fail
    fa(&mut a as *mut A);
    //@ open_points_to(&a);
}

// S cannot name the call's result.
fn names_result(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ on_unwind { assert r == n; } //~should_fail
    let r = may_panic(n);
    r
}

//@ pred gift() = false;

// S cannot produce a chunk from nothing.
unsafe fn produces_chunk(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t) &*& gift();
{
    //@ on_unwind { close gift(); } //~should_fail
    may_panic(n)
}

struct B { a: u64 }

//@ pred <B>.own(t, b) = true;

impl B {
    unsafe fn bump(&mut self)
    //@ req thread_token(?t) &*& full_borrow(?k, <B>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& full_borrow(k, <B>.full_borrow_content(t, self)) &*& [q]lifetime_token(k);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
    {
        //@ open_full_borrow(q, k, <B>.full_borrow_content(t, self));
        //@ open B_full_borrow_content(t, self)();
        if self.a == 7 {
            //@ close B_full_borrow_content(t, self)();
            //@ close_full_borrow(<B>.full_borrow_content(t, self));
            //@ leak full_borrow(_, _);
            panic!();
        }
        self.a = 1;
        //@ leak B_own(t, _);
        //@ close B_own(t, B { a: 1 });
        //@ close B_full_borrow_content(t, self)();
        //@ close_full_borrow(<B>.full_borrow_content(t, self));
    }
}

// Without its on_unwind block, G2 is refused as before.
unsafe fn g2_without_block(a: u64)
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut b = B { a };
    //@ close B_own(t, B { a: a });
    //@ close B_full_borrow_content(t, &b)();
    //@ let k = begin_lifetime();
    //@ borrow(k, B_full_borrow_content(t, &b));
    {
        //@ let_lft 'c = k;
        b.bump/*@::<'c>@*/();
        //@ leak full_borrow(_, _);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, B_full_borrow_content(t, &b));
    //@ open B_full_borrow_content(t, &b)();
    //@ leak B_own(t, _);
} //~should_fail

// S runs before on_unwind_ens is checked: what S uses up is not there for it. Leaking the thread token does not dodge the check.
fn leaks_thread_token(n: u64) -> u64
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t); //~should_fail
{
    //@ on_unwind { leak thread_token(_); }
    may_panic(n)
}

// Without its on_unwind block, G3 is refused as before (the array field is not there as `array_` when the locals are freed).
unsafe fn g3_without_block(n: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut a = A { n, d: [0; 4] };
    //@ close_points_to(&a);
    fa(&mut a as *mut A);
    //@ open_points_to(&a);
} //~should_fail

fn main() {}
