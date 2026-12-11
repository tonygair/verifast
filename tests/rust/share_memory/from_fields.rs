// SOUNDNESS (G258). S_share_memory for structs whose only bytes are those of a type parameter. It can be about the share of a field, or say that there are no
// bytes. This file is only about S_share_memory: the other lemmas are assumed. The PhantomData<*mut T> and the Copy save the lemmas about variance,
// Send, Sync and dropping.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::marker::PhantomData;

pub struct S { v: UnsafeCell<u64> }
//@ pred <S>.own(t, s) = true;

// Honest: the share is that of the field.
pub struct Wrap<T: Copy> { v: T, m: PhantomData<*mut T> }
/*@
pred<T> <Wrap<T>>.own(t, s) = true;
pred<T> <Wrap<T>>.share(k, t, l) = [_](<T>.share)(k, t, &(*l).v);

lem Wrap_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Wrap<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]Wrap_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]Wrap_share::<T>(k1, t, l);
{ assume(false); }

lem Wrap_share_full<T>(k: lifetime_t, t: thread_id_t, l: *Wrap<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, Wrap_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]Wrap_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_Wrap<T>(p: *Wrap<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Wrap_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Wrap_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<Wrap<T>>(p));
{ assume(false); }

lem Wrap_share_memory<T>(k: lifetime_t, t: thread_id_t, l: *Wrap<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Wrap_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(?i) &*&
        if i == 2 { field_is_shared(k, t, &(*ref_origin(l)).v) } else { i == 3 &*& field_has_no_bytes(&(*ref_origin(l)).v) };
{
    open Wrap_share::<T>(k, t, l);
    if std::mem::size_of::<T>() == 0 {
        close field_has_no_bytes(&(*ref_origin(l)).v);
        close exists::<i32>(3);
    } else {
        close exists(&(*l).v);
        close field_is_shared(k, t, &(*ref_origin(l)).v);
        close exists::<i32>(2);
    }
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}
@*/

// The share says that T is S, and that the address is valid. The field is not shared.
pub struct NotShared<T: Copy> { v: T, m: PhantomData<*mut T> }
/*@
pred<T> <NotShared<T>>.own(t, s) = typeid(T) == typeid(S);
pred<T> <NotShared<T>>.share(k, t, l) = typeid(T) == typeid(S) &*& is_valid_ref_address::<T>(&(*ref_origin(l)).v) == true;

lem NotShared_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *NotShared<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]NotShared_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]NotShared_share::<T>(k1, t, l);
{ assume(false); }

lem NotShared_share_full<T>(k: lifetime_t, t: thread_id_t, l: *NotShared<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, NotShared_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]NotShared_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_NotShared<T>(p: *NotShared<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]NotShared_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]NotShared_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<NotShared<T>>(p));
{ assume(false); }

lem NotShared_share_memory<T>(k: lifetime_t, t: thread_id_t, l: *NotShared<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]NotShared_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(?i) &*&
        if i == 2 { field_is_shared(k, t, &(*ref_origin(l)).v) } else { i == 3 &*& field_has_no_bytes(&(*ref_origin(l)).v) };
{
    open NotShared_share::<T>(k, t, l);
    if std::mem::size_of::<T>() == 0 {
        close field_has_no_bytes(&(*ref_origin(l)).v);
        close exists::<i32>(3);
    } else {
        close exists(&(*l).v);
        close field_is_shared(k, t, &(*ref_origin(l)).v); //~should_fail
        close exists::<i32>(2);
    }
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}
@*/

// The share says nothing, and the lemma claims that there are no bytes.
pub struct NoBytes<T: Copy> { v: T, m: PhantomData<*mut T> }
/*@
pred<T> <NoBytes<T>>.own(t, s) = true;
pred<T> <NoBytes<T>>.share(k, t, l) = true;

lem NoBytes_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *NoBytes<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]NoBytes_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]NoBytes_share::<T>(k1, t, l);
{ assume(false); }

lem NoBytes_share_full<T>(k: lifetime_t, t: thread_id_t, l: *NoBytes<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, NoBytes_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]NoBytes_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_NoBytes<T>(p: *NoBytes<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]NoBytes_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]NoBytes_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<NoBytes<T>>(p));
{ assume(false); }

lem NoBytes_share_memory<T>(k: lifetime_t, t: thread_id_t, l: *NoBytes<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]NoBytes_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(?i) &*& i == 3 &*& field_has_no_bytes(&(*ref_origin(l)).v);
{
    close field_has_no_bytes(&(*ref_origin(l)).v); //~should_fail
    close exists::<i32>(3);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_) &*& [_]NoBytes_share::<T>(_, _, _);
}
@*/

// VeriFast treats an UnsafeCell<T> as a T. Its share is not there for the taking either.
pub struct CellOf<T: Copy> { v: UnsafeCell<T>, m: PhantomData<*mut T> }
/*@
pred<T> <CellOf<T>>.own(t, s) = std::mem::size_of::<T>() != 0;
pred<T> <CellOf<T>>.share(k, t, l) = std::mem::size_of::<T>() != 0 &*& is_valid_ref_address(ref_origin(l)) == true;

lem CellOf_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CellOf<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]CellOf_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]CellOf_share::<T>(k1, t, l);
{ assume(false); }

lem CellOf_share_full<T>(k: lifetime_t, t: thread_id_t, l: *CellOf<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, CellOf_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]CellOf_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_CellOf<T>(p: *CellOf<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CellOf_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CellOf_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<CellOf<T>>(p));
{ assume(false); }

lem CellOf_share_memory<T>(k: lifetime_t, t: thread_id_t, l: *CellOf<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]CellOf_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(?i) &*& i == 2 &*& field_is_shared(k, t, &(*ref_origin(l)).v);
{
    open CellOf_share::<T>(k, t, l);
    close exists(&(*l).v);
    close field_is_shared(k, t, &(*ref_origin(l)).v); //~should_fail
    close exists::<i32>(2);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}
@*/

fn main() {}
