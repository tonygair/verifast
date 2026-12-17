// A place x is lent for a lifetime through a new `&mut`: lend_begin, lend_end and lend_end2 (G235). Until the lifetime ends, x can't be used.
// Run with -track_ref_mut -ignore_unwind_paths -allow_should_fail -allow_dead_code. Each bad_ is refused; the ok_ next to it differs only in what is wrong.

/*@

lem ok_lend_end<'a, T>(t: thread_id_t, x: *T, p: *T)
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& ref_mut_end_token::<T>(p, x) &*& *p |-> ?v &*& <T>.own(t, v);
    ens full_borrow('a, <T>.full_borrow_content(t, p)) &*& [q]lifetime_token('a);
{
    lend_end::<'a, T>(t, x, p);
}

lem bad_keep_token<'a, T>(t: thread_id_t, x: *T, p: *T)
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& ref_mut_end_token::<T>(p, x) &*& *p |-> ?v &*& <T>.own(t, v);
    ens full_borrow('a, <T>.full_borrow_content(t, p)) &*& [q]lifetime_token('a) &*& ref_mut_end_token::<T>(p, x); //~should_fail
{
    lend_end::<'a, T>(t, x, p);
}

lem bad_without_token<'a, T>(t: thread_id_t, x: *T, p: *T)
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& *p |-> ?v &*& <T>.own(t, v);
    ens full_borrow('a, <T>.full_borrow_content(t, p)) &*& [q]lifetime_token('a);
{
    lend_end::<'a, T>(t, x, p); //~should_fail
}

@*/

// ---- The item of an iterator

unsafe fn item<'a, T: 'a>(x: *mut T) -> Option<&'a mut T>
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& match result { Option::None => false, Option::Some(r) => <&'a mut T>.own(t, r) };
{
    //@ lend_begin::<'a, T>(t, x);
    let o = Some(&mut *x);
    /*@
    match o {
        Option::None => {}
        Option::Some(r) => {
            lend_end::<'a, T>(t, x, r as *T);
            close_ref_mut_own::<'a, T>(t, r);
        }
    }
    @*/
    o
}

unsafe fn bad_item_false<'a, T: 'a>(x: *mut T)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens false; //~should_fail
{
    //@ lend_begin::<'a, T>(t, x);
    let o = Some(&mut *x);
    /*@
    match o {
        Option::None => {}
        Option::Some(r) => { lend_end::<'a, T>(t, x, r as *T); leak full_borrow('a, _); leak [_]lifetime_token('a) &*& thread_token(t); }
    }
    @*/
}

unsafe fn ok_two_items<'a, T: 'a>(x: *mut T, y: *mut T)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& full_borrow('a, <T>.full_borrow_content(t, y)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let a = item/*@::<'a, T>@*/(x);
    let b = item/*@::<'a, T>@*/(y);
    std::process::abort();
}

unsafe fn bad_item_twice<'a, T: 'a>(x: *mut T, y: *mut T)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& full_borrow('a, <T>.full_borrow_content(t, y)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let a = item/*@::<'a, T>@*/(x);
    let b = item/*@::<'a, T>@*/(x); //~should_fail
    std::process::abort();
}

unsafe fn bad_item_old_write<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    let a = item/*@::<'a, u8>@*/(x);
    *x = 5; //~should_fail
    std::process::abort();
}

// The item is written, its lifetime ends, and then x is written.
unsafe fn write_item<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    match item/*@::<'a, u8>@*/(x) {
        None => {}
        Some(a) => {
            //@ open_ref_mut_own::<'a, u8>(t, a);
            //@ open_full_borrow(q, 'a, <u8>.full_borrow_content(t, a));
            //@ open_full_borrow_content::<u8>(t, a);
            //@ leak <u8>.own(t, _);
            *a = 6;
            //@ close u8_own(t, 6);
            //@ close_full_borrow_content::<u8>(t, a);
            //@ close_full_borrow(<u8>.full_borrow_content(t, a));
            //@ leak full_borrow('a, _);
        }
    }
}

unsafe fn ok_old_after_lifetime(x: *mut u8)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> 5;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u8_own(t, v);
        //@ close_full_borrow_content::<u8>(t, x);
        //@ borrow('k, <u8>.full_borrow_content(t, x));
        write_item/*@::<'k>@*/(x);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, <u8>.full_borrow_content(t, x));
    //@ open_full_borrow_content::<u8>(t, x);
    //@ leak <u8>.own(t, _);
    *x = 5;
}

unsafe fn bad_old_before_lifetime_ends(x: *mut u8)
//@ req thread_token(?t) &*& *x |-> ?v;
//@ ens thread_token(t) &*& *x |-> 5;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u8_own(t, v);
        //@ close_full_borrow_content::<u8>(t, x);
        //@ borrow('k, <u8>.full_borrow_content(t, x));
        write_item/*@::<'k>@*/(x);
    }
    //@ borrow_end(k, <u8>.full_borrow_content(t, x)); //~should_fail
    //@ open_full_borrow_content::<u8>(t, x);
    //@ leak <u8>.own(t, _);
    *x = 5;
}

unsafe fn ok_item_in_lifetime<'a>(a: &'a mut u8)
//@ req thread_token(?t) &*& <&'a mut u8>.own(t, a) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ open_ref_mut_own::<'a, u8>(t, a);
    //@ lend_begin::<'a, u8>(t, a as *u8);
    *a = 3;
    std::process::abort();
}

unsafe fn bad_item_after_lifetime<'a>(a: &'a mut u8)
//@ req thread_token(?t) &*& <&'a mut u8>.own(t, a) &*& lifetime_token('a);
//@ ens true;
{
    //@ open_ref_mut_own::<'a, u8>(t, a);
    //@ end_lifetime('a);
    //@ lend_begin::<'a, u8>(t, a as *u8); //~should_fail
    *a = 3;
    std::process::abort();
}

// ---- The old pointer, or a raw copy of the new reference, while x is lent

unsafe fn ok_raw_copy_before<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_begin::<'a, u8>(t, x);
    //@ leak <u8>.own(t, _);
    let r = &mut *x;
    let c = r as *mut u8;
    *c = 1;
    //@ close u8_own(t, 1);
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    //@ leak full_borrow('a, _);
}

unsafe fn bad_raw_copy_after<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_begin::<'a, u8>(t, x);
    let r = &mut *x;
    let c = r as *mut u8;
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    *c = 1; //~should_fail
    //@ leak full_borrow('a, _);
}

unsafe fn ok_old_read_before<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, u8>(t, x);
    let v = *x;
    let r = &mut *x;
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    std::process::abort();
}

unsafe fn bad_old_read_after<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, u8>(t, x);
    let r = &mut *x;
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    let v = *x; //~should_fail
    std::process::abort();
}

unsafe fn ok_new_lent_again<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, u8>(t, x);
    let r = &mut *x;
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    //@ lend_begin::<'a, u8>(t, r as *u8);
    std::process::abort();
}

unsafe fn bad_old_lent_again<'a>(x: *mut u8)
//@ req thread_token(?t) &*& full_borrow('a, <u8>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, u8>(t, x);
    let r = &mut *x;
    //@ lend_end::<'a, u8>(t, x, r as *u8);
    //@ lend_begin::<'a, u8>(t, x); //~should_fail
    std::process::abort();
}

// ---- An item that a function got with its ownership is passed on: this needs open_ref_mut_own

unsafe fn consume<'a, T: 'a>(p: (usize, &'a mut T)) -> usize
//@ req thread_token(?t) &*& <&'a mut T>.own(t, p.1);
//@ ens thread_token(t);
{
    //@ leak <&'a mut T>.own(t, p.1);
    p.0
}

unsafe fn ok_for_each_step<'a, T: 'a>(x: *mut T)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let Some(r) = item/*@::<'a, T>@*/(x) else { std::process::abort() };
    //@ open_ref_mut_own::<'a, T>(t, r);
    //@ lend_begin::<'a, T>(t, r as *T);
    consume/*@::<'a, T>@*/({
        let p: (usize, &'a mut T) = (0, r);
        //@ lend_end::<'a, T>(t, r as *T, p.1 as *T);
        //@ close_ref_mut_own::<'a, T>(t, p.1);
        p
    });
}

// ---- The callee returns the reference, or None, and after None the old pointer is used again

unsafe fn opt<'a, T: 'a>(b: &'a mut T, c: bool) -> Option<&'a mut T>
//@ req thread_token(?t) &*& ref_mut_end_token::<T>(b as *T, ?x) &*& close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& *b |-> ?v &*& <T>.own(t, v);
/*@
ens thread_token(t) &*& match result {
    Option::None => close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), q) &*& ref_mut_end_token::<T>(b as *T, x) &*& *b |-> ?w &*& <T>.own(t, w),
    Option::Some(r) => [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(t, r as *T))
};
@*/
{
    if c {
        None
    } else {
        let o = Some(&mut *b);
        //@ match o { Option::None => {} Option::Some(r) => { lend_end2::<'a, T>(t, x, b as *T, r as *T); } }
        o
    }
}

unsafe fn ok_again_after_none<'a, T: 'a>(x: *mut T, c: bool)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, T>(t, x);
    match opt/*@::<'a, T>@*/(&mut *x, c) {
        Some(ret) => std::process::abort(),
        None => {
            //@ end_ref_mut_::<T>();
            let r = &mut *x;
            std::process::abort()
        }
    }
}

unsafe fn bad_again_after_some<'a, T: 'a>(x: *mut T, c: bool)
//@ req thread_token(?t) &*& full_borrow('a, <T>.full_borrow_content(t, x)) &*& [?q]lifetime_token('a);
//@ ens true;
{
    //@ lend_begin::<'a, T>(t, x);
    match opt/*@::<'a, T>@*/(&mut *x, c) {
        Some(ret) => {
            let r = &mut *x; //~should_fail
            std::process::abort()
        }
        None => std::process::abort(),
    }
}

fn main() {}
