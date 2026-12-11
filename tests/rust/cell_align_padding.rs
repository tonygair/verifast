// SOUNDNESS (G382). A struct with repr(align(N)) whose only field is an UnsafeCell. The padding after the field is not in the UnsafeCell, so nobody may
// write it while a shared reference to the struct is in use.
use std::cell::UnsafeCell;

/*@

lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem valid_ref_address_of_ref<T>(r: *T, p: *T)
    req is_valid_ref_address(ref_origin(p)) == true &*& ref_origin(r) == ref_origin(p);
    ens is_valid_ref_address(r) == true;
{
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_min_addr((r as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_max_addr((r as pointer).provenance);
}

@*/

// 1. A share that keeps the whole struct, padding included: nothing is left to lock for a new reference.

#[repr(C, align(4))]
pub struct Whole { c: UnsafeCell<u8> }

/*@

pred <Whole>.own(t, s) = true;

pred <Whole>.share(k, t, l) =
    is_valid_ref_address(ref_origin(l)) == true &*&
    [_]nonatomic_borrow(k, t, MaskNshrSingle(ref_origin(l)), <Whole>.full_borrow_content(t, ref_origin(l)));

lem Whole_share_full(k: lifetime_t, t: thread_id_t, l: *Whole)
    req atomic_mask(MaskTop) &*& full_borrow(k, <Whole>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_](<Whole>.share(k, t, l)) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, <Whole>.full_borrow_content(t, l));
    open <Whole>.full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close <Whole>.full_borrow_content(t, l)();
    close_full_borrow_m(<Whole>.full_borrow_content(t, l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskNshrSingle(ref_origin(l)), <Whole>.full_borrow_content(t, l));
    close <Whole>.share(k, t, l);
    leak <Whole>.share(k, t, l);
}

lem Whole_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Whole)
    req lifetime_inclusion(k1, k) == true &*& [_](<Whole>.share(k, t, l));
    ens [_](<Whole>.share(k1, t, l));
{
    open <Whole>.share(k, t, l);
    nonatomic_borrow_mono(k, k1, t, MaskNshrSingle(ref_origin(l)), <Whole>.full_borrow_content(t, ref_origin(l)));
    close <Whole>.share(k1, t, l);
    leak <Whole>.share(k1, t, l);
}

lem init_ref_Whole(p: *Whole)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_](<Whole>.share(?k, ?t, x)) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_](<Whole>.share(k, t, p)) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    ref_init_perm_inv::<Whole>();
    open <Whole>.share(k, t, x);
    close <Whole>.share(k, t, p);
    leak <Whole>.share(k, t, p);
    valid_ref_address_of_ref(p, x);
    open_ref_init_perm_Whole(p);
    close_ref_initialized_Whole(p); //~should_fail
}

lem Whole_share_memory(k: lifetime_t, t: thread_id_t, l: *Whole)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Whole_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).c) } else { false } };
{
    open <Whole>.share(k, t, l);
    let m = MaskNshrSingle(ref_origin(l));
    open thread_token(t);
    thread_token_split(t, MaskTop, m);
    open_nonatomic_borrow_m(k, t, m, q);
    open <Whole>.full_borrow_content(t, ref_origin(l))();
    close exists(false);
    close place_has_memory(ref_origin(l));
    close exists::<i32>(0);
    leak atomic_mask(_) &*& partial_thread_token(_, _) &*& close_nonatomic_borrow_token(_, _, _, _, _) &*& <Whole>.own(_, _);
}

@*/

// 2. A share that keeps the cell for writing, and lends the padding for reading: a new reference can lock a part of the padding.

#[repr(C, align(4))]
pub struct S { c: UnsafeCell<u8> }

/*@

pred <S>.own(t, s) = true;

pred_ctor S_cell(l: *S)() = (*l).c |-> ?v;
pred_ctor S_padding_(l: *S)(;) = struct_S_padding(l);

pred <S>.share(k, t, l) =
    is_valid_ref_address(ref_origin(l)) == true &*&
    [_]nonatomic_borrow(k, t, MaskNshrSingle(ref_origin(l)), S_cell(ref_origin(l))) &*&
    [_]frac_borrow(k, S_padding_(l));

lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, <S>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_](<S>.share(k, t, l)) &*& [q]lifetime_token(k);
{
    let k1 = open_full_borrow_strong_m(k, <S>.full_borrow_content(t, l), q);
    open <S>.full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    open_points_to(l);
    leak <S>.own(t, _);
    close S_cell(l)();
    close S_padding_(l)();
    close sep(S_cell(l), S_padding_(l))();
    produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(S_cell(l), S_padding_(l)), k1, <S>.full_borrow_content(t, l))() {
        open sep(S_cell(l), S_padding_(l))();
        open S_cell(l)();
        open S_padding_(l)();
        close_points_to(l);
        close <S>.own(t, *l);
        close <S>.full_borrow_content(t, l)();
    } {
        close_full_borrow_strong_m(k1, <S>.full_borrow_content(t, l), sep(S_cell(l), S_padding_(l)));
    }
    full_borrow_mono(k1, k, sep(S_cell(l), S_padding_(l)));
    full_borrow_split_m(k, S_cell(l), S_padding_(l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskNshrSingle(ref_origin(l)), S_cell(l));
    full_borrow_into_frac_m(k, S_padding_(l));
    close <S>.share(k, t, l);
    leak <S>.share(k, t, l);
}

lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_](<S>.share(k, t, l));
    ens [_](<S>.share(k1, t, l));
{
    open <S>.share(k, t, l);
    nonatomic_borrow_mono(k, k1, t, MaskNshrSingle(ref_origin(l)), S_cell(ref_origin(l)));
    frac_borrow_mono(k, k1, S_padding_(l));
    close <S>.share(k1, t, l);
    leak <S>.share(k1, t, l);
}

lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_](<S>.share(?k, ?t, x)) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_](<S>.share(k, t, p)) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    ref_init_perm_inv::<S>();
    open <S>.share(k, t, x);
    valid_ref_address_of_ref(p, x);
    open_ref_init_perm_S(p);
    open_frac_borrow_for_init_ref_lemma(S_padding_(x), q);
    open [?f]S_padding_(x)();
    init_ref_padding_S(p, 1/2);
    close_ref_initialized_S(p);
    close [f/2]S_padding_(p)();
    {
        pred Ctx() = ref_padding_end_token(p, x, f/2) &*& [f/2]struct_S_padding(x);
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<S>(Ctx, f, S_padding_(p), p, S_padding_(x))() {
            open Ctx();
            open [f/2]S_padding_(p)();
            open_ref_initialized_S(p);
            end_ref_padding_S(p);
            close [f]S_padding_(x)();
        } {
            close Ctx();
            close_frac_borrow_for_init_ref_lemma::<S>();
        }
    }
    close <S>.share(k, t, p);
    leak <S>.share(k, t, p);
}

lem S_share_memory(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]S_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).c) } else { false } };
{
    open <S>.share(k, t, l);
    let m = MaskNshrSingle(ref_origin(l));
    open thread_token(t);
    thread_token_split(t, MaskTop, m);
    open_nonatomic_borrow_m(k, t, m, q);
    open S_cell(ref_origin(l))();
    let c = &(*ref_origin(l)).c;
    close exists(false);
    close place_has_memory(c);
    close field_has_memory(c);
    close exists::<i32>(1);
    leak atomic_mask(_) &*& partial_thread_token(_, _) &*& close_nonatomic_borrow_token(_, _, _, _, _) &*& [_]frac_borrow(_, _);
}

@*/

impl S {
    pub fn set_cell<'a>(&'a self, v: u8) {
        unsafe {
            //@ open <S>.share('a, _t, self);
            //@ open thread_token(_t);
            //@ let mask = MaskNshrSingle(ref_origin(self));
            //@ thread_token_split(_t, MaskTop, mask);
            //@ open_nonatomic_borrow('a, _t, mask, _q_a);
            //@ open S_cell(ref_origin(self))();
            let p = self.c.get();
            *p = v;
            //@ assert partial_thread_token(_t, ?mask1);
            //@ close S_cell(ref_origin(self))();
            //@ close_nonatomic_borrow();
            //@ thread_token_merge(_t, mask1, mask);
            //@ close thread_token(_t);
        }
    }

    pub fn set_whole<'a>(&'a self, v: u8) {
        unsafe {
            //@ open <S>.share('a, _t, self);
            //@ open thread_token(_t);
            //@ let mask = MaskNshrSingle(ref_origin(self));
            //@ thread_token_split(_t, MaskTop, mask);
            //@ open_nonatomic_borrow('a, _t, mask, _q_a);
            //@ open S_cell(ref_origin(self))();
            let p = self.c.get() as *mut S;
            std::ptr::write(p, S { c: UnsafeCell::new(v) }); //~should_fail
        }
    }
}

// 3. Without repr(align(N)), there is no padding: all of the struct is in the UnsafeCell, and nothing has to be locked.

#[repr(C)]
pub struct NoPadding { c: UnsafeCell<u8> }

/*@

pred <NoPadding>.own(t, s) = true;

lem no_padding(p: *NoPadding)
    req ref_init_perm(p, ?x) &*& is_valid_ref_address(p) == true;
    ens ref_initialized(p);
{
    open_ref_init_perm_NoPadding(p);
    close_ref_initialized_NoPadding(p, 1);
}

@*/

fn main() {}
