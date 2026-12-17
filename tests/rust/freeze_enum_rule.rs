// share_full_borrow_Freeze: what can be done with the part that is lent, and with the rest. BAD must be refused.
#![allow(dead_code)]
pub enum E<'a> { A(u8), B, R(&'a u8) }

unsafe fn mention<'a>(_: *const E<'a>)
//@ req true;
//@ ens true;
{}

/*@
lem lend<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>, f: real)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < f &*& [f](*l |-> ?v) &*& <E<'a>>.own(t, v);
    ens [q]lifetime_token(k) &*& [_](<E<'a>>.share)(k, t, l) &*& borrow_end_token(k, Freeze_borrow_content::<E<'a>>(t, l, f));
{
    produce_type_interp::<E<'a>>();
    close Freeze_borrow_content::<E<'a>>(t, l, f)();
    borrow(k, Freeze_borrow_content::<E<'a>>(t, l, f));
    share_full_borrow_Freeze::<E<'a>>(k, t, l, f);
    leak type_interp::<E<'a>>();
}

lem back<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>, f: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& borrow_end_token(k, Freeze_borrow_content::<E<'a>>(t, l, f));
    ens [f](*l |-> ?v) &*& <E<'a>>.own(t, v);
{
    borrow_end(k, Freeze_borrow_content::<E<'a>>(t, l, f));
    open Freeze_borrow_content::<E<'a>>(t, l, f)();
}

// CONTROL: two halves for two lifetimes, both ended: the full permission is back. (That the value is the same is not known.)
lem both_ended<'a>(t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req *l |-> ?v &*& <E<'a>>.own(t, v) &*& <E<'a>>.own(t, v);
    ens *l |-> ?w;
{
    let k1 = begin_lifetime();
    let k2 = begin_lifetime();
    lend::<'a>(k1, t, l, 1/2);
    lend::<'a>(k2, t, l, 1/2);
    end_lifetime(k1);
    end_lifetime(k2);
    back::<'a>(k1, t, l, 1/2);
    back::<'a>(k2, t, l, 1/2);
    leak <E<'a>>.own(t, _) &*& <E<'a>>.own(t, _);
}

// BAD: as both_ended, and something false.
lem both_ended_false<'a>(t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req *l |-> ?v &*& <E<'a>>.own(t, v) &*& <E<'a>>.own(t, v);
    ens false;
{
    let k1 = begin_lifetime();
    let k2 = begin_lifetime();
    lend::<'a>(k1, t, l, 1/2);
    lend::<'a>(k2, t, l, 1/2);
    end_lifetime(k1);
    end_lifetime(k2);
    back::<'a>(k1, t, l, 1/2);
    back::<'a>(k2, t, l, 1/2);
    points_to_limits(l);
    assert false; //~should_fail
}

// BAD: only one of the two lifetimes has ended.
lem one_ended<'a>(t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req *l |-> ?v &*& <E<'a>>.own(t, v) &*& <E<'a>>.own(t, v);
    ens true;
{
    let k1 = begin_lifetime();
    let k2 = begin_lifetime();
    lend::<'a>(k1, t, l, 1/2);
    lend::<'a>(k2, t, l, 1/2);
    end_lifetime(k1);
    back::<'a>(k1, t, l, 1/2);
    back::<'a>(k2, t, l, 1/2); //~should_fail
}

// BAD: the same half twice.
lem same_half<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req lifetime_token(k) &*& [1/2](*l |-> ?v) &*& <E<'a>>.own(t, v) &*& <E<'a>>.own(t, v);
    ens true;
{
    lend::<'a>(k, t, l, 1/2);
    lend::<'a>(k, t, l, 1/2); //~should_fail
}

// BAD: the end token used twice.
lem back_twice<'a>(t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req *l |-> ?v &*& <E<'a>>.own(t, v);
    ens true;
{
    let k = begin_lifetime();
    lend::<'a>(k, t, l, 1/2);
    end_lifetime(k);
    back::<'a>(k, t, l, 1/2);
    back::<'a>(k, t, l, 1/2); //~should_fail
}

// BAD: more comes back than was lent.
lem more_back<'a>(t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req [1/2](*l |-> ?v) &*& <E<'a>>.own(t, v);
    ens true;
{
    let k = begin_lifetime();
    lend::<'a>(k, t, l, 1/4);
    end_lifetime(k);
    back::<'a>(k, t, l, 1/2); //~should_fail
}

// BAD: the borrow is kept after the rule has used it.
lem borrow_kept<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req type_interp::<E<'a>>() &*& lifetime_token(k) &*& full_borrow(k, Freeze_borrow_content::<E<'a>>(t, l, 1/2));
    ens true;
{
    share_full_borrow_Freeze::<E<'a>>(k, t, l, 1/2);
    open_full_borrow(1/2, k, Freeze_borrow_content::<E<'a>>(t, l, 1/2)); //~should_fail
}

// BAD: the lifetime has ended.
lem dead<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req type_interp::<E<'a>>() &*& [_]lifetime_dead_token(k) &*& full_borrow(k, Freeze_borrow_content::<E<'a>>(t, l, 1/2));
    ens true;
{
    share_full_borrow_Freeze::<E<'a>>(k, t, l, 1/2); //~should_fail
}

// BAD: uninitialized bytes.
lem uninit<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>, v: E<'a>)
    nonghost_callers_only
    req lifetime_token(k) &*& [1/2](*l |-?-> none) &*& <E<'a>>.own(t, v);
    ens true;
{
    close Freeze_borrow_content::<E<'a>>(t, l, 1/2)(); //~should_fail
}

// BAD: the `own` of another value, and the one of another thread.
lem other_value<'a>(k: lifetime_t, t: thread_id_t, l: *E<'a>, w: E<'a>)
    nonghost_callers_only
    req lifetime_token(k) &*& [1/2](*l |-> ?v) &*& <E<'a>>.own(t, w);
    ens true;
{
    close Freeze_borrow_content::<E<'a>>(t, l, 1/2)(); //~should_fail
}

lem other_thread<'a>(k: lifetime_t, t: thread_id_t, t2: thread_id_t, l: *E<'a>)
    nonghost_callers_only
    req lifetime_token(k) &*& [1/2](*l |-> ?v) &*& <E<'a>>.own(t2, v);
    ens true;
{
    close Freeze_borrow_content::<E<'a>>(t, l, 1/2)(); //~should_fail
}
@*/

// BAD: a write, and a free (which needs the bytes), with the rest while the share lives.
unsafe fn write_rest<'a>(l: *mut E<'a>)
//@ req thread_token(?t) &*& *l |-> ?v &*& <E<'a>>.own(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ lend::<'a>(k, t, l, 1/2);
    l.write(E::B); //~should_fail
}

unsafe fn free_rest<'a>(l: *mut E<'a>)
//@ req thread_token(?t) &*& *l |-> ?v &*& <E<'a>>.own(t, v) &*& std::alloc::alloc_block(l as *u8, std::alloc::Layout::new::<E<'a>>());
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ lend::<'a>(k, t, l, 1/2);
    //@ to_u8s_::<E<'a>>(l);
    std::alloc::dealloc(l as *mut u8, std::alloc::Layout::new::<E<'a>>()); //~should_fail
}

fn main() {}
