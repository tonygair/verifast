// Does VeriFast enforce "memory moves only along release -> acquire edges" (rule T2 of the G64 model)?
// Here `*d` is handed from `send` to `receive` RAW, in the atomic space's invariant, and both atomic steps are Relaxed. In Rust the
// receiver's non-atomic write to `*d` races with the sender's: a data race, undefined behaviour. This MUST be refused.
//   c == 0: not sent;  c == 1: sent (the invariant holds `*d` itself);  c == 2: received.
use std::sync::atomic::{AtomicUsize, Ordering};

/*@

fix Nh() -> *u8 { 42 as *u8 }
fix Mh() -> mask_t { MaskSingle(Nh) }

lem ghost_full_and_half(g: i32)
    req ghost_cell::<bool>(g, ?a) &*& [1/2]ghost_cell::<bool>(g, ?b);
    ens false;
{
    ghost_cell_fraction_info::<bool>(g);
}

pred_ctor Inv(c: *std::sync::atomic::AtomicUsize, d: *u32, g: i32)() =
    [_]std::sync::atomic::ra_access(ref_origin(c)) &*&
    std::sync::atomic::ra_cell(ref_origin(c), ?n, nil) &*&
    if n == 0 {
        [1/2]ghost_cell::<bool>(g, false)
    } else if n == 1 {
        ghost_cell::<bool>(g, true) &*& *d |-> _
    } else {
        n == 2 &*& ghost_cell::<bool>(g, true)
    };

@*/

unsafe fn send(c: &AtomicUsize, d: *mut u32)
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _ &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    *d = 41; // a plain, non-atomic write
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g)) &*& [1/2]ghost_cell::<bool>(g, false) &*& *d |-> _;
        pred Post(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 1, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n != 0 { ghost_full_and_half(g); }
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
        c.fetch_add(1, Ordering::Relaxed);
        //@ open Post(_);
    }
}

unsafe fn receive(c: &AtomicUsize, d: *mut u32)
//@ req [_]exists::<i32>(?g) &*& [_]atomic_space(Mh, Inv(c, d, g)) &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k);
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mh, Inv(c, d, g));
        pred Post(res: std::result::Result<usize, usize>) =
            match res { Result::Ok(x) => x == 1 &*& *d |-> _, Result::Err(x) => true };
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 1, 2, false, false, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mh, Inv(c, d, g));
            open Inv(c, d, g)();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            close Inv(c, d, g)();
            close_atomic_space(Mh);
            close Post(res);
        };
        @*/
        //@ close Pre();
        r = c.compare_exchange(1, 2, Ordering::Relaxed, Ordering::Relaxed);
        //@ open Post(r);
    }
    match r {
        Ok(_) => {
            *d = 42; // a plain write that races with the sender's
            //@ leak *d |-> _;
        }
        Err(_) => {}
    }
}

fn main() {}
