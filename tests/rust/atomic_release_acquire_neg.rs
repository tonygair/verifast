// G64 stage 1 negative tests (design doc §5): each weakening of an ordering, or each use of a right the step does not
// give, must be rejected. Setting as in atomic_release_acquire.rs: c == 1 not sent, 0 sent (payload holds *d),
// 2 received.
use std::sync::atomic::{fence, AtomicUsize, Ordering};

/*@

fix Nh() -> *u8 { 42 as *u8 }
fix Mh() -> mask_t { MaskSingle(Nh) }

pred_ctor data_(d: *u32)() = *d |-> _;

lem ghost_full_and_half(g: i32)
    req ghost_cell::<bool>(g, ?a) &*& [1/2]ghost_cell::<bool>(g, ?b);
    ens false;
{
    ghost_cell_fraction_info::<bool>(g);
}

pred_ctor Inv(c: *std::sync::atomic::AtomicUsize, d: *u32, g: i32)() =
    [_]std::sync::atomic::ra_access(ref_origin(c)) &*& // a dummy fraction: access forever, no conversion back (R10)
    std::sync::atomic::ra_cell(ref_origin(c), ?n, ?ps) &*&
    if n == 1 {
        [1/2]ghost_cell::<bool>(g, false) &*& ps == nil
    } else if n == 0 {
        ghost_cell::<bool>(g, true) &*& ps == cons(data_(d), nil)
    } else {
        n == 2 &*& ghost_cell::<bool>(g, true) &*& ps == nil
    };

@*/

// N1 (R1): the release done with a Relaxed RMW (fetch_add of usize::MAX, i.e. -1): putting the data in is refused.
unsafe fn n1_send_relaxed(c: &AtomicUsize, d: *mut u32)
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _ &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _;
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, usize::MAX, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n != 1 { ghost_full_and_half(g); }
            close data_(d)();
            std::sync::atomic::ra_deposit(ref_origin(c), data_(d)); //~should_fail
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            ghost_cell_mutate::<bool>(g, true);
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(usize::MAX, Ordering::Relaxed);
        //@ open Post(_);
    }
}

// N2 (R4): the relaxed receiver without its fence: the data stays pending.
unsafe fn n2_receive_no_fence(c: &AtomicUsize, d: *mut u32) -> bool
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& if result { *d |-> _ } else { true };
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(res: std::result::Result<usize, usize>) =
            match res { Result::Ok(x) => x == 0 &*& std::sync::atomic::acq_pending(data_(d)), Result::Err(x) => true };
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 0, 2, false, false, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            if res == std::result::Result::Ok(0) {
                std::sync::atomic::ra_take_pending(ref_origin(c));
            }
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(res);
        };
        @*/
        //@ close Pre();
        r = c.compare_exchange(0, 2, Ordering::Relaxed, Ordering::Relaxed);
        //@ open Post(r);
    }
    match r {
        Ok(_) => {
            //@ open data_(d)(); //~should_fail
            true
        }
        Err(_) => false,
    }
}

// N3 (R3): a Relaxed RMW taking the data out ready to use.
unsafe fn n3_relaxed_take(c: &AtomicUsize, d: *mut u32) -> bool
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 0, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n == 0 {
                std::sync::atomic::ra_take(ref_origin(c)); //~should_fail
                open data_(d)();
                leak *d |-> _;
                close data_(d)();
                std::sync::atomic::ra_take_pending(ref_origin(c));
                leak std::sync::atomic::acq_pending(_);
            }
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_add(0, Ordering::Relaxed);
        //@ open Post(_);
    }
    true
}

// N4 (R2, same cell only): an Acquire CAS on `e` used to take the payload released into `c`.
unsafe fn n4_acquire_other_cell(c: &AtomicUsize, e: &AtomicUsize, d: *mut u32)
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& std::sync::atomic::ra_cell(ref_origin(e), _, _) &*& [_]std::sync::atomic::ra_access(ref_origin(e)) &*& [_]frac_borrow(?k, ref_initialized_(e)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g)) &*& std::sync::atomic::ra_cell(ref_origin(e), _, _) &*& [_]std::sync::atomic::ra_access(ref_origin(e));
        pred Post(res: std::result::Result<usize, usize>) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(e, 5, 6, false, true, false, false, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n == 0 {
                std::sync::atomic::ra_take(ref_origin(c)); //~should_fail
            }
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            leak std::sync::atomic::ra_cell(ref_origin(e), _, _);
            close Post(res);
        };
        @*/
        //@ close Pre();
        let _ = e.compare_exchange(5, 6, Ordering::Acquire, Ordering::Relaxed);
        //@ open Post(_);
    }
}

// N6 (§3.1): putting a resource in outside an atomic step (no step token).
unsafe fn n6_no_step(c: &AtomicUsize, d: *mut u32)
//@ req std::sync::atomic::ra_cell(ref_origin(c), ?n, ?ps) &*& *d |-> _;
//@ ens std::sync::atomic::ra_cell(ref_origin(c), n, cons(data_(d), ps));
{
    //@ close data_(d)();
    //@ std::sync::atomic::ra_deposit(ref_origin(c), data_(d)); //~should_fail
}

// N7 (R7): a weak CAS that "succeeds whenever the values match": the spurious failure gives nothing.
unsafe fn n7_weak_cas_assumed(c: &AtomicUsize, d: *mut u32) -> bool
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(res: std::result::Result<usize, usize>) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 0, 2, true, true, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            if n == 0 {
                std::sync::atomic::ra_take(ref_origin(c)); //~should_fail
                open data_(d)();
                leak *d |-> _;
            }
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(res);
        };
        @*/
        //@ close Pre();
        let _ = c.compare_exchange_weak(0, 2, Ordering::Acquire, Ordering::Relaxed);
        //@ open Post(_);
    }
    true
}

// N8 (§3.3): orderings outside the model are refused.
unsafe fn n8_release_fence()
//@ req std::sync::atomic::acq_pending(?P);
//@ ens P();
{
    fence(Ordering::Release); //~should_fail
}

// (Passed as a parameter: rustc's own lint rejects a literal `fence(Ordering::Relaxed)`.)
unsafe fn n8_relaxed_fence(o: Ordering)
//@ req o == std::sync::atomic::Ordering::Relaxed &*& std::sync::atomic::acq_pending(?P);
//@ ens P();
{
    fence(o); //~should_fail
}

unsafe fn n8_relaxed_store(c: &AtomicUsize)
//@ req [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    c.store(1, Ordering::Relaxed); //~should_fail
}

unsafe fn n8_relaxed_fetch_sub(c: &AtomicUsize)
//@ req [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    c.fetch_sub(1, Ordering::Relaxed); //~should_fail
}

// N9 (stage-1 loads): a Relaxed load needs a step that touches an `ra_cell`; with no evidence that the location is
// an atomic `ra_cell` location (it could be plain memory written non-atomically elsewhere), it is refused.
unsafe fn n9_load_without_cell(c: &AtomicUsize) -> usize
//@ req [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    c.load(Ordering::Relaxed) //~should_fail
}

// N10 (keeper's check for the ref-init lemma): the SeqCst `load` (the `AtomicUsize` ghost-op spec) cannot reach an
// `ra_cell`-backed location: its op needs the `AtomicUsize` points-to chunk, which an `ra_cell` never yields.
unsafe fn n10_seqcst_load_on_ra_cell(c: &AtomicUsize, d: *mut u32) -> usize
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(v: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::AtomicUsize_load_ghop(c, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::is_AtomicUsize_load_op(?op, _, ?P, ?Q);
            op(); //~should_fail
            assert Q(?v);
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(v);
        };
        @*/
        //@ close Pre();
        r = c.load(Ordering::SeqCst);
        //@ open Post(r);
    }
    r
}

fn main() {}
