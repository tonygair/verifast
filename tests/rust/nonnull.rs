// verifast_options{ignore_ref_creation}

/*@
pred<T> <ptr::NonNull<T>>.own(t, nonNull;) = nonNull.pointer as usize != 0;

lem ptr::NonNull_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& ptr::NonNull_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& ptr::NonNull_own::<T1>(t, ptr::NonNull::<T1> { pointer: v.pointer as *_ });
{
    open ptr::NonNull_own::<T0>(t, v);
    close ptr::NonNull_own::<T1>(t, ptr::NonNull::<T1> { pointer: v.pointer as *_ });
}

pred_ctor ptr::NonNull_frac_bc<T>(t: thread_id_t, l: *ptr::NonNull<T>)(;) = (*l).pointer |-> ?p &*& ptr::struct_NonNull_padding(l) &*& ptr::NonNull_own(t, ptr::NonNull::<T> { pointer: p });
pred<T> <ptr::NonNull<T>>.share(k, t, l) =
    frac_borrow(k, ptr::NonNull_frac_bc(t, l));

lem ptr::NonNull_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *ptr::NonNull<T>)
    req lifetime_inclusion(k1, k) == true &*& [_]ptr::NonNull_share(k, t, l);
    ens [_]ptr::NonNull_share(k1, t, l);
{
    open <ptr::NonNull<T>>.share(k, t, l);
    frac_borrow_mono(k, k1, ptr::NonNull_frac_bc(t, l));
    assert [?q]frac_borrow(k1, _);
    close [q]<ptr::NonNull<T>>.share(k1, t, l);
}

lem ptr::NonNull_share_upcast<T0, T1>(k: lifetime_t, t: thread_id_t, l: *ptr::NonNull<T0>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& [_]ptr::NonNull_share::<T0>(k, t, l) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<ptr::NonNull<T0>, ptr::NonNull<T1>>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]ptr::NonNull_share::<T1>(k, t, l as *ptr::NonNull<T1>);
{
    let l1 = l as *ptr::NonNull<T1>;
    open <ptr::NonNull<T0>>.share(k, t, l);
    produce_lem_ptr_chunk implies_frac(ptr::NonNull_frac_bc(t, l), ptr::NonNull_frac_bc(t, l1))() {
        open [?f]ptr::NonNull_frac_bc::<T0>(t, l)();
        open [f]ptr::NonNull_own::<T0>(t, ?v);
        close_points_to(l, f);
        points_to_upcast::<ptr::NonNull<T0>, ptr::NonNull<T1>>(l);
        ptr::NonNull_upcast::<T0, T1>(v);
        open_points_to(l1);
        close [f]ptr::NonNull_own::<T1>(t, ptr::NonNull::<T1> { pointer: v.pointer as *_ });
        close [f]ptr::NonNull_frac_bc::<T1>(t, l1)();
    } {
        produce_lem_ptr_chunk implies_frac(ptr::NonNull_frac_bc(t, l1), ptr::NonNull_frac_bc(t, l))() {
            open [?f]ptr::NonNull_frac_bc::<T1>(t, l1)();
            open [f]ptr::NonNull_own::<T1>(t, ?v1);
            close_points_to(l1, f);
            let v = ptr::NonNull::<T0> { pointer: v1.pointer as *_ };
            ptr::NonNull_upcast::<T0, T1>(v);
            points_to_downcast::<ptr::NonNull<T0>, ptr::NonNull<T1>>(l, v);
            open_points_to(l);
            close [f]ptr::NonNull_own::<T0>(t, v);
            close [f]ptr::NonNull_frac_bc::<T0>(t, l)();
        } {
            frac_borrow_implies(k, ptr::NonNull_frac_bc(t, l), ptr::NonNull_frac_bc(t, l1));
        }
    }
    assert [?q]frac_borrow(k, ptr::NonNull_frac_bc(t, l1));
    close [q]<ptr::NonNull<T1>>.share(k, t, l1);
}

lem ptr::NonNull_share_full<T>(k: lifetime_t, t: thread_id_t, l: *ptr::NonNull<T>)
    req atomic_mask(MaskTop) &*& full_borrow(k, ptr::NonNull_full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens atomic_mask(MaskTop) &*& [_]ptr::NonNull_share(k, t, l) &*& [q]lifetime_token(k);
{
    produce_lem_ptr_chunk implies(ptr::NonNull_frac_bc(t, l), ptr::NonNull_full_borrow_content(t, l))(){
        open ptr::NonNull_frac_bc::<T>(t, l)();
        close ptr::NonNull_full_borrow_content::<T>(t, l)();
    }{
        produce_lem_ptr_chunk implies(ptr::NonNull_full_borrow_content(t, l), ptr::NonNull_frac_bc(t, l))(){
            open <ptr::NonNull<T>>.full_borrow_content(t, l)();
            close ptr::NonNull_frac_bc::<T>(t, l)();
        }{
            full_borrow_implies(k, ptr::NonNull_full_borrow_content(t, l), ptr::NonNull_frac_bc(t, l));
            full_borrow_into_frac_m(k, ptr::NonNull_frac_bc(t, l));
        }
    }
    assert [?qf]frac_borrow(k, ptr::NonNull_frac_bc(t, l));
    close [qf]<ptr::NonNull<T>>.share(k, t, l);
}

lem ptr::init_ref_NonNull<T>(p: *ptr::NonNull<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]ptr::NonNull_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]ptr::NonNull_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}

lem ptr::NonNull_copy<T>(k: lifetime_t, t: thread_id_t, l: *ptr::NonNull<T>)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& [_]ptr::NonNull_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& exists::<ptr::NonNull<T>>(?v) &*& [_]frac_borrow(k, mk_points_to::<ptr::NonNull<T>>(l, v)) &*& ptr::NonNull_own::<T>(t, v);
{
    open ptr::NonNull_share::<T>(k, t, l);
    open_frac_borrow_strong_(k, ptr::NonNull_frac_bc(t, l), q);
    open [?f]ptr::NonNull_frac_bc::<T>(t, l)();
    open [f]ptr::NonNull_own::<T>(t, ?v);
    close_points_to(l, f);
    close [f]mk_points_to::<ptr::NonNull<T>>(l, v)();
    close scaledp(f, mk_points_to(l, v))();
    produce_lem_ptr_chunk restore_frac_borrow(True, scaledp(f, mk_points_to(l, v)), f, ptr::NonNull_frac_bc(t, l))() {
        open scaledp(f, mk_points_to(l, v))();
        open [f]mk_points_to::<ptr::NonNull<T>>(l, v)();
        open_points_to(l);
        close [f]ptr::NonNull_own::<T>(t, v);
        close [f]ptr::NonNull_frac_bc::<T>(t, l)();
    } {
        close True();
        close_frac_borrow_strong_();
    }
    full_borrow_into_frac(k, scaledp(f, mk_points_to(l, v)));
    frac_borrow_implies_scaled(k, f, mk_points_to(l, v));
    close ptr::NonNull_own::<T>(t, v);
    close exists(v);
}

@*/

pub mod ptr {
    pub struct NonNull<T> {
        pointer: *const T,
    }

    impl<T> NonNull<T> {
        pub fn from(reference: &mut T) -> Self {
            let r = NonNull {
                pointer: reference as *mut T,
            };
            //@ points_to_limits(reference);
            //@ close <ptr::NonNull<T>>.own(_t, r);
            r
        }

        pub unsafe fn new_unchecked(ptr: *mut T) -> Self
            //@ req true;
            //@ ens result.pointer == ptr;
            //@ on_unwind_ens false;
        {
            NonNull { pointer: ptr }
        }

        // TODO: It is a good example to show the unsoundness w.r.t. aliasing semantics of Rust
        pub unsafe fn as_ref<'a>(&'a self) -> &'a T
            //@ req [?q](*self).pointer |-> ?p;
            //@ ens [q](*self).pointer |-> p;
            //@ on_unwind_ens false;
        {
            &*self.pointer
        }

        pub fn as_ptr(self) -> *mut T {
            //@ open <ptr::NonNull<T>>.own(_t, self);
            self.pointer as *mut T
        }
    }

    impl<T> Copy for NonNull<T> {}
    impl<T> Clone for NonNull<T> {
        fn clone<'a>(&'a self) -> Self {
            //@ open ptr::NonNull_share::<T>()('a, _t, self);
            //@ open_frac_borrow('a, ptr::NonNull_frac_bc(_t, self), _q_a);
            //@ open ptr::NonNull_frac_bc::<T>(_t, self)();
            let r = *self;
            //@ open <ptr::NonNull<T>>.own(_t, r);
            //@ assert [?qp](*self).pointer |-> _;
            //@ close [qp]<ptr::NonNull<T>>.own()(_t, r);
            //@ close [qp]ptr::NonNull_frac_bc::<T>(_t, self)();
            //@ close_frac_borrow(qp, ptr::NonNull_frac_bc(_t, self));
            //@ close <ptr::NonNull<T>>.own(_t, r);
            r
        }
    }
}
