// G64 R10 (TRUSTED, pending Tony's ruling): an `ra_cell` goes back to plain memory only with the whole cell (empty
// payload) and the whole `ra_access`; an access fraction comes back to the converter only through a payload, i.e.
// along a release -> acquire edge. Single-threaded here: the point is which steps the rules allow.
use std::sync::atomic::{fence, AtomicUsize, Ordering};

/*@

pred_ctor half_access(c: *std::sync::atomic::AtomicUsize)() = [1/2]std::sync::atomic::ra_access(c);

@*/

// Positive: the whole cell and the whole access give the memory back.
unsafe fn convert(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, ?v, nil) &*& std::sync::atomic::ra_access(c);
//@ ens *(c as *usize) |-> v;
{
    //@ std::sync::atomic::ra_cell_to_usize(c);
}

// Positive: half of the access is released into the payload (R1), taken back by an Acquire CAS (R2), then converted.
unsafe fn release_then_acquire_then_convert(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, 7, nil) &*& std::sync::atomic::ra_access(c) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& *(c as *usize) |-> ?v;
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(c, 7, nil) &*& std::sync::atomic::ra_access(c);
        pred Post(r: usize) = std::sync::atomic::ra_cell(c, 7, cons(half_access(c), nil)) &*& [1/2]std::sync::atomic::ra_access(c);
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 0, false, true, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            close half_access(c)();
            std::sync::atomic::ra_deposit(c, half_access(c));
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(0, Ordering::Release);
        //@ open Post(_);
    }
    {
        /*@
        pred Pre2() = std::sync::atomic::ra_cell(c, 7, cons(half_access(c), nil)) &*& [1/2]std::sync::atomic::ra_access(c);
        pred Post2(res: std::result::Result<usize, usize>) = std::sync::atomic::ra_cell(c, ?v, nil) &*& std::sync::atomic::ra_access(c);
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 7, 8, false, true, false, false, Pre2, Post2)() {
            open Pre2();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            std::sync::atomic::ra_take(c);
            open half_access(c)();
            close Post2(res);
        };
        @*/
        //@ close Pre2();
        let _ = c.compare_exchange(7, 8, Ordering::Acquire, Ordering::Relaxed);
        //@ open Post2(_);
    }
    //@ std::sync::atomic::ra_cell_to_usize(c);
}

// N11: the half taken back by a Relaxed CAS with no fence stays pending; the conversion lacks it.
unsafe fn n11_relaxed_no_fence(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, 7, cons(half_access(c), nil)) &*& [1/2]std::sync::atomic::ra_access(c) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(c, 7, cons(half_access(c), nil)) &*& [1/2]std::sync::atomic::ra_access(c);
        pred Post(res: std::result::Result<usize, usize>) = std::sync::atomic::ra_cell(c, ?v, nil) &*& [1/2]std::sync::atomic::ra_access(c) &*& std::sync::atomic::acq_pending(half_access(c));
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 7, 8, false, false, false, false, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            std::sync::atomic::ra_take_pending(c);
            close Post(res);
        };
        @*/
        //@ close Pre();
        let _ = c.compare_exchange(7, 8, Ordering::Relaxed, Ordering::Relaxed);
        //@ open Post(_);
    }
    //@ std::sync::atomic::ra_cell_to_usize(c); //~should_fail
    //@ leak *(c as *usize) |-> _;
    //@ leak std::sync::atomic::acq_pending(_);
}

// N12: only a fraction of the cell.
unsafe fn n12_cell_fraction(c: &AtomicUsize)
//@ req [1/2]std::sync::atomic::ra_cell(c, ?v, nil) &*& std::sync::atomic::ra_access(c);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(c); //~should_fail
    //@ leak *(c as *usize) |-> _;
}

// N13: only a fraction of the access.
unsafe fn n13_access_fraction(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, ?v, nil) &*& [1/2]std::sync::atomic::ra_access(c);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(c); //~should_fail
    //@ leak *(c as *usize) |-> _;
}

// N14: a second conversion (the cell and the access are used up by the first).
unsafe fn n14_twice(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, ?v, nil) &*& std::sync::atomic::ra_access(c);
//@ ens true;
{
    //@ std::sync::atomic::ra_cell_to_usize(c);
    //@ std::sync::atomic::ra_cell_to_usize(c); //~should_fail
    //@ leak *(c as *usize) |-> _;
}

// N15: an operation by a thread holding no access fraction.
unsafe fn n15_op_without_access(c: &AtomicUsize)
//@ req std::sync::atomic::ra_cell(c, ?v, nil) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = std::sync::atomic::ra_cell(c, v, nil);
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 0, false, false, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op(); //~should_fail
            assert Q(?v0);
            leak std::sync::atomic::ra_cell(c, _, _);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(0, Ordering::Relaxed);
        //@ open Post(_);
    }
}

fn main() {}
