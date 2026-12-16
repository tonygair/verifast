// Reading an integer or a bool through a shared reference, when the heap holds the share of the place and a part of the token of its
// lifetime: VeriFast opens the fractured borrow, reads and closes it, as init_ref_readonly_points_to_shared does by hand (see
// try_read_through_share in verify_expr.ml). GOOD must verify. BAD must be refused at the marked line: each is a way in which the
// automatic step could give more than the step by hand.
#![allow(dead_code)]
use std::alloc::{alloc, dealloc, Layout};

// GOOD: safe functions. The share and the token come from the contract that is generated for the signature.
fn read_u8<'a>(x: &'a u8) -> u8 { *x }
fn read_u32<'a>(x: &'a u32) -> u32 { *x }
fn read_i64<'a>(x: &'a i64) -> i64 { *x }
fn read_usize<'a>(x: &'a usize) -> usize { *x }
fn read_bool<'a>(x: &'a bool) -> bool { *x }
fn shift<'a>(x: &'a u8) -> u64 { 1u64 << (*x & 0x3f) }

// GOOD: the share as `<u8>.share`, which is u8_share.
unsafe fn read_share_pred<'a>(x: &'a u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<u8>.share('a, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *x
}

// GOOD: the value is within the bounds of its type.
unsafe fn read_bounds<'a>(x: &'a u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let v = *x;
    //@ assert 0 <= v &*& v <= 255;
}

// GOOD: the heap is as it was. The share and the whole token are still there.
unsafe fn read_keeps_heap<'a>(x: &'a u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
{
    *x
}

// GOOD: a share made here, read while its lifetime is alive. The memory comes back when the lifetime has ended, and is freed.
unsafe fn lend_read_free()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    *p = 42;
    //@ let k = begin_lifetime();
    //@ close u8_full_borrow_content(t, p)();
    //@ borrow(k, u8_full_borrow_content(t, p));
    //@ full_borrow_into_frac(k, u8_full_borrow_content(t, p));
    let v = *p;
    //@ end_lifetime(k);
    //@ borrow_end(k, u8_full_borrow_content(t, p));
    //@ open u8_full_borrow_content(t, p)();
    dealloc(p, layout);
}

// BAD: the share says nothing about the value.
unsafe fn read_value_unknown<'a>(x: &'a u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let v = *x;
    //@ assert v == 0; //~should_fail
}

// BAD: the value may be the largest of its type.
fn read_inc<'a>(x: &'a u8) -> u8 {
    *x + 1 //~should_fail
}

// BAD (completeness only): two reads give two new values. They are equal in Rust, but that is not known here.
unsafe fn read_twice<'a>(x: &'a u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let a = *x;
    let b = *x;
    //@ assert a == b; //~should_fail
}

// BAD: no share.
unsafe fn read_no_share<'a>(x: &'a u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *x //~should_fail
}

// BAD: no part of the token of the share's lifetime.
unsafe fn read_no_token<'a>(x: &'a u8) -> u8
//@ req thread_token(?t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t);
{
    *x //~should_fail
}

// BAD: the token of another lifetime.
unsafe fn read_other_lifetime(x: *const u8) -> u8
//@ req thread_token(?t) &*& [_]frac_borrow(?k1, u8_full_borrow_content(t, x)) &*& [?q]lifetime_token(?k2);
//@ ens thread_token(t) &*& [q]lifetime_token(k2);
{
    *x //~should_fail
}

// BAD: only 'static's token, for a share at another lifetime.
unsafe fn read_static_token(x: *const u8) -> u8
//@ req thread_token(?t) &*& [_]frac_borrow(?k, u8_full_borrow_content(t, x));
//@ ens thread_token(t);
{
    //@ produce_lifetime_token_static();
    *x //~should_fail
}

// BAD: the share is for another thread.
unsafe fn read_other_thread<'a>(x: &'a u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, ?t1, x);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *x //~should_fail
}

// BAD: no thread token.
unsafe fn read_no_thread_token<'a>(x: &'a u8) -> u8
//@ req [?q]lifetime_token('a) &*& [_]u8_share('a, ?t, x);
//@ ens [q]lifetime_token('a);
{
    *x //~should_fail
}

// BAD: the share is for another place.
unsafe fn read_other_place<'a>(x: &'a u8, y: &'a u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *y //~should_fail
}

// BAD: the share is for another type at the same place.
unsafe fn read_other_type<'a>(x: *const u8) -> i8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *(x as *const i8) //~should_fail
}

// BAD: a write to a place that is only shared. (rustc refuses a cast of `&T` to `*mut T` before a write, so the pointer is raw here.)
unsafe fn write_through_share<'a>(x: *mut u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    *x = 1; //~should_fail
}

// BAD: a write with ptr::write.
unsafe fn ptr_write_through_share<'a>(x: *mut u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    std::ptr::write(x, 1); //~should_fail
}

// BAD: a read and then a write: the read must not leave a chunk behind.
unsafe fn read_then_write<'a>(x: *mut u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let v = *x;
    *x = v; //~should_fail
}

// BAD: in ghost code, where open_frac_borrow may not be used.
unsafe fn ghost_read<'a>(x: &'a u8)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, u8_full_borrow_content(t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ let v = *x; //~should_fail
}

/*@
// BAD: in a lemma.
lem lemma_read(x: *u8) -> u8
    req thread_token(?t) &*& [_]frac_borrow(?k, u8_full_borrow_content(t, x)) &*& [?q]lifetime_token(k);
    ens thread_token(t) &*& [q]lifetime_token(k);
{
    return *x; //~should_fail
}
@*/

// BAD: types that are not integers or bool, read by value: a Copy struct (whose derived clone already reads a field through `&self`),
// a char, a raw pointer. (`&&u8` and `[u8; 1]` are refused before any read: their contracts cannot be generated yet.)
#[derive(Clone, Copy)] //~should_fail
struct P { a: u8 }
fn read_struct<'a>(x: &'a P) -> P { *x } //~should_fail
fn read_char<'a>(x: &'a char) -> char { *x } //~should_fail
fn read_raw_ptr<'a>(x: &'a *const u8) -> *const u8 { *x } //~should_fail

// BAD: the lifetime has ended. The share is still in the heap, but its token is gone.
unsafe fn read_after_end()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    *p = 42;
    //@ let k = begin_lifetime();
    //@ close u8_full_borrow_content(t, p)();
    //@ borrow(k, u8_full_borrow_content(t, p));
    //@ full_borrow_into_frac(k, u8_full_borrow_content(t, p));
    //@ end_lifetime(k);
    let v = *p; //~should_fail
}

// BAD (G258): the memory is freed after the lifetime has ended, and then read through the old share.
unsafe fn read_after_free()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    *p = 42;
    //@ let k = begin_lifetime();
    //@ close u8_full_borrow_content(t, p)();
    //@ borrow(k, u8_full_borrow_content(t, p));
    //@ full_borrow_into_frac(k, u8_full_borrow_content(t, p));
    //@ end_lifetime(k);
    //@ borrow_end(k, u8_full_borrow_content(t, p));
    //@ open u8_full_borrow_content(t, p)();
    dealloc(p, layout);
    let v = *p; //~should_fail
}

// BAD (G258): as read_after_free, with a new lifetime alive whose token is held, and 'static's token.
unsafe fn read_after_free_other_token()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    *p = 42;
    //@ let k = begin_lifetime();
    //@ close u8_full_borrow_content(t, p)();
    //@ borrow(k, u8_full_borrow_content(t, p));
    //@ full_borrow_into_frac(k, u8_full_borrow_content(t, p));
    //@ end_lifetime(k);
    //@ borrow_end(k, u8_full_borrow_content(t, p));
    //@ open u8_full_borrow_content(t, p)();
    dealloc(p, layout);
    //@ let k2 = begin_lifetime();
    //@ produce_lifetime_token_static();
    let v = *p; //~should_fail
}

unsafe fn take_u32(p: *mut u32)
//@ req *p |-> _;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ leak *p |-> _;
}

// BAD (G258): a u32, shared as u32_share. After the lifetime, the memory comes back and is given away; then it is read through the old share.
unsafe fn read_after_give_away()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let layout = Layout::new::<u32>();
    let p = alloc(layout) as *mut u32;
    if p.is_null() {
        std::alloc::handle_alloc_error(layout);
    }
    //@ from_u8s_(p);
    *p = 42;
    //@ let k = begin_lifetime();
    //@ close u32_full_borrow_content(t, p)();
    //@ borrow(k, u32_full_borrow_content(t, p));
    //@ full_borrow_into_frac(k, u32_full_borrow_content(t, p));
    //@ close u32_share(k, t, p);
    //@ leak u32_share(k, t, p);
    let a = *p;
    //@ end_lifetime(k);
    //@ borrow_end(k, u32_full_borrow_content(t, p));
    //@ open u32_full_borrow_content(t, p)();
    take_u32(p);
    let v = *p; //~should_fail
}

fn main() {}
