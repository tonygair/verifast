// S1 option B: `init_ref_ra_cell` initialises a shared reference to an `ra_cell` location (as Arc does with
// `&self.inner().strong`), with no -ignore_ref_creation. Only the `ra_cell` specs can reach the location through it.
use std::sync::atomic::{AtomicUsize, Ordering};

struct Inner {
    strong: AtomicUsize,
    data: u32,
}

/*@

fix Nh() -> *u8 { 42 as *u8 }
fix Mh() -> mask_t { MaskSingle(Nh) }

pred_ctor Inv(o: *std::sync::atomic::AtomicUsize)() = std::sync::atomic::ra_cell(o, _, _) &*& [_]std::sync::atomic::ra_access(o);

@*/

// The count field becomes an ra_cell location in an atomic space; then `&(*inner).strong` is created and loaded from.
unsafe fn share_and_load<'a>(inner: *mut Inner) -> usize
//@ req (*inner).strong |-> ?s &*& [?q]lifetime_token('a) &*& pointer_within_limits(&(*inner).strong) == true;
//@ ens [q]lifetime_token('a);
{
    //@ std::sync::atomic::AtomicUsize_to_usize(&(*inner).strong);
    //@ std::sync::atomic::usize_to_ra_cell(&(*inner).strong as *usize);
    //@ let o = ref_origin(&(*inner).strong);
    //@ leak std::sync::atomic::ra_access(o);
    //@ close Inv(o)();
    //@ create_atomic_space(Mh, Inv(o));
    //@ leak atomic_space(Mh, Inv(o));
    //@ let p = precreate_ref(&(*inner).strong);
    //@ std::sync::atomic::init_ref_ra_cell('a, p);
    //@ let f = open_frac_borrow('a, ref_initialized_(p), q);
    //@ open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    let a: &AtomicUsize = &(*inner).strong;
    //@ close [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    //@ close_frac_borrow(f, ref_initialized_(p));
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(o));
        pred Post() = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_load_ghop(a, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(o));
            open Inv(o)();
            assert std::sync::atomic::is_ra_load_op(?op, _, ?P, ?Q);
            op();
            close Inv(o)();
            close_atomic_space(Mh);
            close Post();
        };
        @*/
        //@ close Pre();
        r = a.load(Ordering::Relaxed);
        //@ open Post();
    }
    r
}

// N10-style: through the same kind of reference, the SeqCst load (the `AtomicUsize` ghost-op spec) cannot reach the
// location: its op needs `AtomicUsize(a, _)`, a points-to, which an ra_cell never yields.
unsafe fn seqcst_load_refused<'a>(inner: *mut Inner) -> usize
//@ req (*inner).strong |-> ?s &*& [?q]lifetime_token('a) &*& pointer_within_limits(&(*inner).strong) == true;
//@ ens [q]lifetime_token('a);
{
    //@ std::sync::atomic::AtomicUsize_to_usize(&(*inner).strong);
    //@ std::sync::atomic::usize_to_ra_cell(&(*inner).strong as *usize);
    //@ let o = ref_origin(&(*inner).strong);
    //@ leak std::sync::atomic::ra_access(o);
    //@ close Inv(o)();
    //@ create_atomic_space(Mh, Inv(o));
    //@ leak atomic_space(Mh, Inv(o));
    //@ let p = precreate_ref(&(*inner).strong);
    //@ std::sync::atomic::init_ref_ra_cell('a, p);
    //@ let f = open_frac_borrow('a, ref_initialized_(p), q);
    //@ open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    let a: &AtomicUsize = &(*inner).strong;
    //@ close [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    //@ close_frac_borrow(f, ref_initialized_(p));
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(o));
        pred Post(v: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::AtomicUsize_load_ghop(a, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(o));
            open Inv(o)();
            assert std::sync::atomic::is_AtomicUsize_load_op(?op, _, ?P, ?Q);
            op(); //~should_fail
            assert Q(?v);
            close Inv(o)();
            close_atomic_space(Mh);
            close Post(v);
        };
        @*/
        //@ close Pre();
        r = a.load(Ordering::SeqCst);
        //@ open Post(r);
    }
    r
}

// Without the lemma (and without the flag), the reference cannot be created.
unsafe fn no_init_refused<'a>(inner: *mut Inner)
//@ req (*inner).strong |-> _ &*& [?q]lifetime_token('a) &*& pointer_within_limits(&(*inner).strong) == true;
//@ ens [q]lifetime_token('a);
{
    let a: &AtomicUsize = &(*inner).strong; //~should_fail
    //@ leak (*inner).strong |-> _;
}

// Two ra_cells can never share an origin: `usize_to_ra_cell` consumes the whole points-to, so a second cell at the
// same place cannot be made.
unsafe fn second_cell_refused(inner: *mut Inner)
//@ req (*inner).strong |-> ?s;
//@ ens true;
{
    //@ std::sync::atomic::AtomicUsize_to_usize(&(*inner).strong);
    //@ std::sync::atomic::usize_to_ra_cell(&(*inner).strong as *usize);
    //@ std::sync::atomic::usize_to_ra_cell(&(*inner).strong as *usize); //~should_fail
    //@ leak std::sync::atomic::ra_cell(_, _, _);
    //@ leak std::sync::atomic::ra_access(_);
}

// `ra_loc` cannot be forged or borrowed from another location: it is produced only by `usize_to_ra_cell`, and an
// `ra_loc` for a different origin does not initialise a reference to this field.
unsafe fn foreign_loc_refused<'a>(inner: *mut Inner, other: *mut Inner)
//@ req [_]std::sync::atomic::ra_loc(ref_origin(&(*other).strong), ?y) &*& [?q]lifetime_token('a) &*& pointer_within_limits(&(*inner).strong) == true;
//@ ens [q]lifetime_token('a);
{
    //@ let p = precreate_ref(&(*inner).strong);
    //@ std::sync::atomic::init_ref_ra_cell('a, p); //~should_fail
    //@ leak ref_precreated_token(_, _);
}

fn main() {}
