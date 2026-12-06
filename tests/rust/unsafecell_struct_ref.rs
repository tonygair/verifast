// SOUNDNESS (G258). As unsafecell_ref.rs, for a struct whose only field is an UnsafeCell. The lemma close_ref_initialized_S asked for nothing, so a
// reference could be made from any raw pointer, also from null. rustc relies on it that a reference is not null: `Some(r)` was `None`.
use std::cell::UnsafeCell;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;

pub struct Outer { s: S }
//@ pred <Outer>.own(t, s) = true;

pub struct G<T> { c: UnsafeCell<T> }
/*@
pred<T> <G<T>>.own(t, s) = <T>.own(t, s.c);
lem G_drop<T>()
    req <G<T>>.own(?t, ?s);
    ens <T>.own(t, s.c);
{
    open <G<T>>.own(t, s);
}
lem G_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& <G<T>>.own(?t0, ?s) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& <G<T>>.own(t1, s);
{
    open <G<T>>.own(t0, s);
    Send::send(t0, t1, s.c);
    close <G<T>>.own(t1, s);
}
@*/

unsafe fn any<'a>(p: *const S) -> Option<&'a S>
//@ req true;
//@ ens match result { Option::None => false, Option::Some(r) => true };
{
    //@ let r = precreate_ref(p);
    //@ close_ref_initialized_S(r, 1); //~should_fail
    //@ leak ref_init_perm(_, _);
    Some(&*p)
    //@ leak ref_initialized(_);
}

unsafe fn misaligned(p: *const S)
//@ req p as usize != 0 &*& pointer_within_limits(p) == true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ ref_init_perm_inv();
    //@ close_ref_initialized_S(r, 1); //~should_fail
    let _r: &S = &*p;
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

unsafe fn generic<T>(p: *const G<T>)
//@ req true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ close_ref_initialized_G::<T>(r, 1); //~should_fail
    let _r: &G<T> = &*p;
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

unsafe fn nested(p: *const Outer)
//@ req true;
//@ ens true;
{
    //@ let r = precreate_ref(p);
    //@ close_ref_initialized_S(&(*r).s, 1); //~should_fail
    //@ close_ref_initialized_Outer(r, 1);
    let _r: &Outer = &*p;
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}

fn main() {}
