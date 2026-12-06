// G64 stage 1: ownership moves only along release -> acquire edges (rules R1-R8 of the trusted model in
// lib.rsspec, mod sync::atomic).
// A one-shot handover of `*d` from a sender to a receiver through the counter `c`:
//   c == 1: not sent;  c == 0: sent (the payload holds `*d`);  c == 2: received.
// The sender releases with `fetch_sub(1, Release)` (R1). The receiver acquires either with an Acquire CAS (R2, R8)
// or with a Relaxed CAS followed by `fence(Acquire)` (R3, R4). The should_fail cases weaken one ordering each.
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

unsafe fn send(c: &AtomicUsize, d: *mut u32)
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _ &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _;
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_sub_ghop(c, 1, false, true, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n != 1 { ghost_full_and_half(g); }
            close data_(d)();
            std::sync::atomic::ra_deposit(ref_origin(c), data_(d));
            assert std::sync::atomic::is_ra_fetch_sub_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            ghost_cell_mutate::<bool>(g, true);
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        c.fetch_sub(1, Ordering::Release);
        //@ open Post(_);
    }
}

// Variant A: an Acquire CAS takes the data when it sees 0 (R2); a failed CAS (R8: Relaxed failure) takes nothing.
unsafe fn receive_acquire(c: &AtomicUsize, d: *mut u32) -> bool
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& if result { *d |-> _ } else { true };
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(res: std::result::Result<usize, usize>) =
            match res { Result::Ok(x) => x == 0 &*& *d |-> _, Result::Err(x) => true };
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 0, 2, false, true, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            if res == std::result::Result::Ok(0) {
                std::sync::atomic::ra_take(ref_origin(c));
                open data_(d)();
            }
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(res);
        };
        @*/
        //@ close Pre();
        r = c.compare_exchange(0, 2, Ordering::Acquire, Ordering::Relaxed);
        //@ open Post(r);
    }
    match r {
        Ok(_) => true,
        Err(_) => false,
    }
}

// Variant B: a Relaxed CAS takes the data as pending (R3); fence(Acquire) opens it (R4).
unsafe fn receive_relaxed_fence(c: &AtomicUsize, d: *mut u32) -> bool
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
            fence(Ordering::Acquire);
            //@ open data_(d)();
            true
        }
        Err(_) => false,
    }
}

// A stage-1 Relaxed load: its step touches the cell; the value is arbitrary and nothing moves.
unsafe fn peek(c: &AtomicUsize, d: *mut u32) -> usize
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post() = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_load_ghop(c, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::is_ra_load_op(?op, _, ?P, ?Q);
            op();
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post();
        };
        @*/
        //@ close Pre();
        r = c.load(Ordering::Relaxed);
        //@ open Post();
    }
    r
}

fn main() {}
