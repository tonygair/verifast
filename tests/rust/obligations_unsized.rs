// SOUNDNESS (G388). Safe code can use P<T> for unsized T, e.g. P<[u8]>, if the struct has `T: ?Sized`. So what has to be proved for P must hold for those too. A
// proof for Sized T only is refused. (The bodies don't matter here.)

pub struct P<T: ?Sized> { p: *const T, n: usize }
unsafe impl<T: ?Sized> Send for P<T> {}
unsafe impl<T: ?Sized> Sync for P<T> {}
impl<T: ?Sized> Clone for P<T> {
    fn clone(&self) -> Self {
        //@ assume(false);
        *self
    }
}
impl<T: ?Sized> Copy for P<T> {}

pub struct D<U, T: ?Sized> { v: U, p: *const T }

/*@

pred<T> <P<T>>.own(t, v) = exists(t);
pred<T> <P<T>>.share(k, t, l) = exists(t);

lem P_own_mono<T0, T1>() //~should_fail
    req type_interp::<T0>() &*& type_interp::<T1>() &*& P_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& P_own::<T1>(t, P::<T1> { p: v.p as *_, n: upcast(v.n) });
{ assume(false); }

lem P_send<T>(t1: thread_id_t) //~should_fail
    req type_interp::<T>() &*& is_Send(typeid(P<T>)) == true &*& P_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& P_own::<T>(t1, v);
{ assume(false); }

lem P_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *P<T>) //~should_fail
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]P_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]P_share::<T>(k1, t, l);
{ assume(false); }

lem P_share_full<T>(k: lifetime_t, t: thread_id_t, l: *P<T>) //~should_fail
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, P_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]P_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_P<T>(p: *P<T>) //~should_fail
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]P_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]P_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }

lem P_sync<T>(t1: thread_id_t) //~should_fail
    req type_interp::<T>() &*& is_Sync(typeid(P<T>)) == true &*& [_]P_share::<T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]P_share::<T>(k, t1, l);
{ assume(false); }

lem P_share_upcast<T0, T1>(k: lifetime_t, t: thread_id_t, l: *P<T0>) //~should_fail
    req type_interp::<T0>() &*& type_interp::<T1>() &*& [_]P_share::<T0>(k, t, l) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P<T0>, P<T1>>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]P_share::<T1>(k, t, l as *P<T1>);
{ assume(false); }

lem P_copy<T>(k: lifetime_t, t: thread_id_t, l: *P<T>) //~should_fail
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& [_]P_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& exists::<P<T>>(?v) &*& [_]frac_borrow(k, mk_points_to::<P<T>>(l, v)) &*& P_own::<T>(t, v);
{ assume(false); }

pred<U, T> <D<U, T>>.own(t, v) = <U>.own(t, v.v);

lem D_own_mono<U0, U1, T0: ?Sized, T1: ?Sized>()
    req type_interp::<U0>() &*& type_interp::<U1>() &*& type_interp::<T0>() &*& type_interp::<T1>() &*& D_own::<U0, T0>(?t, ?v) &*&
        is_subtype_of::<U0, U1>() == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<U0>() &*& type_interp::<U1>() &*& type_interp::<T0>() &*& type_interp::<T1>() &*&
        D_own::<U1, T1>(t, D::<U1, T1> { v: upcast(v.v), p: v.p as *T1 });
{
    open D_own::<U0, T0>(t, v);
    own_mono::<U0, U1>(t, v.v); // U is Sized.
    close D_own::<U1, T1>(t, D::<U1, T1> { v: upcast(v.v), p: v.p as *T1 });
}

lem D_drop<U, T>() //~should_fail
    req D_own::<U, T>(?t, ?v);
    ens <U>.own(t, v.v);
{ open D_own::<U, T>(t, v); }

@*/

fn main() {}
