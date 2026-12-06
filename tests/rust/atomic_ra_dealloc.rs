// G64 R10 (TRUSTED; Tony 2026-12-06 16:04 "Approve R10"): an `ra_cell` goes back to plain memory only with the whole
// cell (empty payload) and the whole `ra_access`, and only at the place it was made from (`ra_loc`); an access fraction
// comes back to the converter only through a payload, i.e. along a release -> acquire edge. Single-threaded here: the
// point is which steps the rules allow. Cells and access are keyed by `ref_origin`.
use std::sync::atomic::{fence, AtomicUsize, Ordering};

/*@

pred_ctor half_access(o: *std::sync::atomic::AtomicUsize)() = [1/2]std::sync::atomic::ra_access(o);

@*/

// Positive: the whole cell and the whole access give the memory back, at the place the cell was made from.
unsafe fn convert(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x);
//@ ens *x |-> v;
{
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c));
}

// Positive: half of the access is released into the payload (R1), taken back by an Acquire CAS (R2), then converted.
unsafe fn release_then_acquire_then_convert(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), 7, nil) &*& std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& *x |-> ?v;
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(ref_origin(c), 7, nil) &*& std::sync::atomic::ra_access(ref_origin(c));
        pred Post(r: usize) = std::sync::atomic::ra_cell(ref_origin(c), 7, cons(half_access(ref_origin(c)), nil)) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c));
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 0, false, true, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            close half_access(ref_origin(c))();
            std::sync::atomic::ra_deposit(ref_origin(c), half_access(ref_origin(c)));
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(0, Ordering::Release);
        //@ open Post(_);
    }
    {
        /*@
        pred Pre2() = std::sync::atomic::ra_cell(ref_origin(c), 7, cons(half_access(ref_origin(c)), nil)) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c));
        pred Post2(res: std::result::Result<usize, usize>) = std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& std::sync::atomic::ra_access(ref_origin(c));
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 7, 8, false, true, false, false, Pre2, Post2)() {
            open Pre2();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            std::sync::atomic::ra_take(ref_origin(c));
            open half_access(ref_origin(c))();
            close Post2(res);
        };
        @*/
        //@ close Pre2();
        let _ = c.compare_exchange(7, 8, Ordering::Acquire, Ordering::Relaxed);
        //@ open Post2(_);
    }
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c));
}

// N11: the half taken back by a Relaxed CAS with no fence stays pending; the conversion lacks it.
unsafe fn n11_relaxed_no_fence(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), 7, cons(half_access(ref_origin(c)), nil)) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(ref_origin(c), 7, cons(half_access(ref_origin(c)), nil)) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c));
        pred Post(res: std::result::Result<usize, usize>) = std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c)) &*& std::sync::atomic::acq_pending(half_access(ref_origin(c)));
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 7, 8, false, false, false, false, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            std::sync::atomic::ra_take_pending(ref_origin(c));
            close Post(res);
        };
        @*/
        //@ close Pre();
        let _ = c.compare_exchange(7, 8, Ordering::Relaxed, Ordering::Relaxed);
        //@ open Post(_);
    }
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c)); //~should_fail
    //@ leak *x |-> _;
    //@ leak std::sync::atomic::acq_pending(_);
}

// N12: only a fraction of the cell.
unsafe fn n12_cell_fraction(c: &AtomicUsize)
//@ req [1/2]std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c)); //~should_fail
    //@ leak *x |-> _;
}

// N13: only a fraction of the access.
unsafe fn n13_access_fraction(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& [1/2]std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c)); //~should_fail
    //@ leak *x |-> _;
}

// N14: a second conversion (the cell and the access are used up by the first).
unsafe fn n14_twice(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& std::sync::atomic::ra_access(ref_origin(c)) &*& [_]std::sync::atomic::ra_loc(ref_origin(c), ?x);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c));
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c)); //~should_fail
    //@ leak *x |-> _;
}

// N15: an operation by a thread holding no access fraction.
unsafe fn n15_op_without_access(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(ref_origin(c), v, nil);
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 0, false, false, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op(); //~should_fail
            assert Q(?v0);
            leak std::sync::atomic::ra_cell(ref_origin(c), _, _);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(0, Ordering::Relaxed);
        //@ open Post(_);
    }
}

// N16: no ra_loc for the location (it was never made from plain memory): no conversion.
unsafe fn n16_no_loc(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?v, nil) &*& std::sync::atomic::ra_access(ref_origin(c));
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(ref_origin(c)); //~should_fail
}

fn main() {}
