// A reference to freed memory, made from a share (G258). K has a share like that of Cell: a nonatomic borrow of the memory. share_full_borrow gives the default
// share of Outer. Then K's borrow is opened and the memory is freed. The share of Outer still gives ref_initialized for an array of Outer, so making the
// reference from a raw pointer has to ask for the memory.
#![allow(dead_code)]
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::cell::UnsafeCell;
pub struct K { v: UnsafeCell<u64> }
//@ pred <K>.own(t, s) = true;
/*@
pred <K>.share(k, t, l) = is_valid_ref_address(l) == true &*&
    [_]nonatomic_borrow(k, t, MaskTop, <K>.full_borrow_content(t, ref_origin(l)));
@*/
pub struct Outer { pub c: K }
pub struct WithArray { a: [Outer; 1] }
//@ pred <WithArray>.own(t, s) = true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true &*& object_pointer_within_limits(p, std::mem::size_of::<T>()) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem K_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *K)
    req lifetime_inclusion(k1, k) == true &*& [_]K_share(k, t, l);
    ens [_]K_share(k1, t, l);
{
    open K_share(k, t, l);
    nonatomic_borrow_mono(k, k1, t, MaskTop, <K>.full_borrow_content(t, ref_origin(l)));
    close K_share(k1, t, l);
    leak K_share(k1, t, l);
}

lem K_share_full(k: lifetime_t, t: thread_id_t, l: *K)
    req atomic_mask(MaskTop) &*& full_borrow(k, K_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]K_share(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, K_full_borrow_content(t, l));
    open K_full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close K_full_borrow_content(t, l)();
    close_full_borrow_m(K_full_borrow_content(t, l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskTop, K_full_borrow_content(t, l));
    close K_share(k, t, l);
    leak K_share(k, t, l);
}

lem init_ref_K(p: *K)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]K_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]K_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open K_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_min_addr((x as pointer).provenance);
    ref_origin_max_addr((x as pointer).provenance);
    close_ref_initialized_K(p, 1);
    close K_share(k, t, p);
    leak K_share(k, t, p);
    close ref_initialized_::<K>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}

lem K_share_memory(k: lifetime_t, t: thread_id_t, l: *K)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]K_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open K_share(k, t, l);
    open thread_token(t);
    open_nonatomic_borrow_m(k, t, MaskTop, q);
    open K_full_borrow_content(t, ref_origin(l))();
    close exists(false);
    close place_has_memory(ref_origin(l));
    close exists::<i32>(0);
    leak atomic_mask(_) &*& close_nonatomic_borrow_token(_, _, _, _, _) &*& K_own(_, _);
}

lem close_array_share1(k: lifetime_t, t: thread_id_t, p: *Outer)
    req [_](<Outer>.share)(k, t, p);
    ens array_share::<Outer>(k, t, p, 1);
{
    close array_share::<Outer>(k, t, p + 1, 0);
    leak array_share::<Outer>(k, t, p + 1, 0);
    close array_share::<Outer>(k, t, p, 1);
}
@*/

unsafe fn array_after_free<'a>(p: *const Outer)
//@ req [?q]lifetime_token('a) &*& [_](<Outer>.share)('a, ?t, p) &*& slice_ptr_valid::<Outer>(p, 1) == true;
//@ ens [q]lifetime_token('a);
{
    let a = p as *const [Outer; 1];
    //@ let r = precreate_ref(a);
    //@ close_array_share1('a, t, p);
    //@ close Array_share::<Outer, 1>()('a, t, a);
    //@ leak Array_share::<Outer, 1>()('a, t, a);
    //@ produce_type_interp::<[Outer; 1]>();
    //@ init_ref_share::<[Outer; 1]>('a, t, r);
    //@ leak type_interp::<[Outer; 1]>();
    //@ open_frac_borrow('a, ref_initialized_(r), q);
    //@ open [?f]ref_initialized_::<[Outer; 1]>(r)();
    let _r: &[Outer; 1] = &*a; //~should_fail
    //@ close [f]ref_initialized_::<[Outer; 1]>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

unsafe fn array_field_after_free<'a>(o: *const WithArray)
//@ req [?q]lifetime_token('a) &*& [_](<Outer>.share)('a, ?t, &(*o).a as *Outer) &*& slice_ptr_valid::<Outer>(&(*o).a as *Outer, 1) == true;
//@ ens [q]lifetime_token('a);
{
    //@ let r = precreate_ref(o);
    //@ open_ref_init_perm_WithArray(r);
    //@ close_array_share1('a, t, &(*o).a as *Outer);
    //@ close Array_share::<Outer, 1>()('a, t, &(*o).a);
    //@ leak Array_share::<Outer, 1>()('a, t, &(*o).a);
    //@ produce_type_interp::<[Outer; 1]>();
    //@ init_ref_share::<[Outer; 1]>('a, t, &(*r).a);
    //@ leak type_interp::<[Outer; 1]>();
    //@ open_frac_borrow('a, ref_initialized_(&(*r).a), q);
    //@ open [?f]ref_initialized_::<[Outer; 1]>(&(*r).a)();
    //@ close_ref_initialized_WithArray(r, f);
    let _r: &WithArray = &*o; //~should_fail
    //@ open_ref_initialized_WithArray(r);
    //@ close [f]ref_initialized_::<[Outer; 1]>(&(*r).a)();
    //@ close_frac_borrow(f, ref_initialized_(&(*r).a));
}

// Control: with the memory, the first function passes.
unsafe fn array_with_memory<'a>(p: *const Outer)
//@ req [?q]lifetime_token('a) &*& [_](<Outer>.share)('a, ?t, p) &*& slice_ptr_valid::<Outer>(p, 1) == true &*& [?g](*(p as *[Outer; 1]) |-> ?v);
//@ ens [q]lifetime_token('a) &*& [g](*(p as *[Outer; 1]) |-> v);
{
    let a = p as *const [Outer; 1];
    //@ let r = precreate_ref(a);
    //@ close_array_share1('a, t, p);
    //@ close Array_share::<Outer, 1>()('a, t, a);
    //@ leak Array_share::<Outer, 1>()('a, t, a);
    //@ produce_type_interp::<[Outer; 1]>();
    //@ init_ref_share::<[Outer; 1]>('a, t, r);
    //@ leak type_interp::<[Outer; 1]>();
    //@ open_frac_borrow('a, ref_initialized_(r), q);
    //@ open [?f]ref_initialized_::<[Outer; 1]>(r)();
    let _r: &[Outer; 1] = &*a;
    //@ close [f]ref_initialized_::<[Outer; 1]>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

// This shows that the share of Outer is still there after the memory is freed.
unsafe fn share_open_free<'a>(p: *mut u8, o: *mut Outer, layout: Layout)
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& o as *u8 == p &*& ref_origin(o) == o &*& *o |-> ?v &*&
        std::alloc::alloc_block(p, layout) &*& layout.size() == std::mem::size_of::<Outer>(); @*/
//@ ens true;
{
    //@ points_to_valid_ref_address(o);
    //@ open_points_to(o);
    //@ close_points_to(o);
    //@ close <K>.own(t, v.c);
    //@ close <Outer>.own(t, v);
    //@ close_full_borrow_content::<Outer>(t, o);
    //@ borrow('a, <Outer>.full_borrow_content(t, o));
    //@ leak borrow_end_token(_, _);
    //@ produce_type_interp::<Outer>();
    //@ share_full_borrow::<Outer>('a, t, o);
    //@ leak type_interp::<Outer>();
    //@ open <Outer>.share('a, t, o);
    //@ assert [_](<K>.share)('a, t, ?c);
    //@ open <K>.share('a, t, c);
    //@ open thread_token(t);
    //@ open_nonatomic_borrow('a, t, MaskTop, q/2);
    //@ open K_full_borrow_content(t, ref_origin(c))();
    //@ leak <K>.own(_, _) &*& close_nonatomic_borrow_token(_, _, _, _, _);
    //@ close <K>.share('a, t, c);
    //@ leak <K>.share('a, t, c);
    //@ close <Outer>.share('a, t, o);
    //@ leak <Outer>.share('a, t, o);
    //@ assert c == &(*o).c;
    //@ assert ref_origin(c) == c;
    //@ close_points_to(o);
    //@ to_u8s_::<Outer>(o);
    dealloc(p, layout);
    array_after_free/*@::<'a>@*/(o);
    //@ leak [_]lifetime_token('a);
}

fn main() {
    unsafe {
        let layout = Layout::new::<Outer>();
        let p = alloc(layout);
        if p.is_null() {
            handle_alloc_error(layout);
        }
        let o = p as *mut Outer;
        //@ std::alloc::alloc_aligned(p);
        //@ from_u8s_::<Outer>(o);
        //@ open_points_to_(o);
        //@ open_points_to_(&(*o).c);
        o.write(Outer { c: K { v: UnsafeCell::new(7) } });
        //@ close_points_to(&(*o).c);
        //@ close_points_to(o);
        //@ produce_lifetime_token_static();
        share_open_free/*@::<'static>@*/(p, o, layout);
        std::process::abort();
    }
}
