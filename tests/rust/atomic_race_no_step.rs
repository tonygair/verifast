// G195, third form (the keeper's idea): like mixed_exploit.rs, but without any SeqCst step. `perform_atomically` (general.rsspec) gives out atomic_mask
// in ordinary code, with no atomic operation at all, so each thread can open the ordinary space Raw whenever it likes.
//   send:    *d = 41; [ghost: park *d in Raw]; c.fetch_add(1, Relaxed) [pass the ghost ticket]
//   receive: c.compare_exchange(1, 2, Relaxed, Relaxed) [get the ghost ticket]; [ghost: take *d out of Raw]; *d = 42
// The only atomic operations are Relaxed, so the two plain writes to *d race. This MUST be refused.
use std::sync::atomic::{AtomicUsize, Ordering};

/*@

fix Nrel() -> *u8 { 42 as *u8 }
fix Mrel() -> mask_t { MaskSingle(Nrel) }
fix Nraw() -> *u8 { 43 as *u8 }
fix Mraw() -> mask_t { MaskSingle(Nraw) }

lem ghost_full_and_half(g: i32)
    req ghost_cell::<bool>(g, ?a) &*& [1/2]ghost_cell::<bool>(g, ?b);
    ens false;
{
    ghost_cell_fraction_info::<bool>(g);
}

pred_ctor Raw(d: *u32, g: i32)() = [1/2]ghost_cell::<i32>(g, ?st) &*& if st == 1 { *d |-> _ } else { true };

pred_ctor Rel(c: *std::sync::atomic::AtomicUsize, g: i32, h: i32)() =
    [_]std::sync::atomic::ra_access(ref_origin(c)) &*&
    std::sync::atomic::ra_cell(ref_origin(c), ?n, nil) &*&
    if n == 0 {
        [1/2]ghost_cell::<bool>(h, false)
    } else if n == 1 {
        ghost_cell::<bool>(h, true) &*& [1/2]ghost_cell::<i32>(g, 1)
    } else {
        n == 2 &*& ghost_cell::<bool>(h, true)
    };

@*/

unsafe fn send(c: &AtomicUsize, d: *mut u32)
/*@
req [_]exists::<pair<i32, i32> >(pair(?g, ?h)) &*& [_]atomic_space(Mrel, Rel(c, g, h)) &*& [_]atomic_space(Mraw, Raw(d, g)) &*&
    [1/2]ghost_cell::<bool>(h, false) &*& [1/2]ghost_cell::<i32>(g, 0) &*& *d |-> _ &*&
    [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
@*/
//@ ens [q]lifetime_token(k);
{
    *d = 41; // a plain write
    /*@
    {
        pred pre() = [_]atomic_space(Mraw, Raw(d, g)) &*& [1/2]ghost_cell::<i32>(g, 0) &*& *d |-> _;
        pred post() = [1/2]ghost_cell::<i32>(g, 1);
        produce_lem_ptr_chunk atomic_block(pre, post)() {
            open pre();
            open_atomic_space(Mraw, Raw(d, g));
            open Raw(d, g)();
            merge_fractions ghost_cell::<i32>(g, _);
            ghost_cell_mutate::<i32>(g, 1);
            close Raw(d, g)();
            close_atomic_space(Mraw);
            close post();
        } {
            close pre();
            perform_atomically();
            open post();
        }
    }
    @*/
    {
        /*@
        pred Pre2() = [_]atomic_space(Mrel, Rel(c, g, h)) &*& [1/2]ghost_cell::<bool>(h, false) &*& [1/2]ghost_cell::<i32>(g, 1);
        pred Post2(r: usize) = true;
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_fetch_add_ghop(c, 1, false, false, Pre2, Post2)() {
            open Pre2();
            open_atomic_space(Mrel, Rel(c, g, h));
            open Rel(c, g, h)();
            assert std::sync::atomic::ra_cell(ref_origin(c), ?n, _);
            if n != 0 { ghost_full_and_half(h); }
            assert std::sync::atomic::is_ra_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            merge_fractions ghost_cell::<bool>(h, _);
            ghost_cell_mutate::<bool>(h, true);
            close Rel(c, g, h)();
            close_atomic_space(Mrel);
            close Post2(v0);
        };
        @*/
        //@ close Pre2();
        c.fetch_add(1, Ordering::Relaxed);
        //@ open Post2(_);
    }
}

unsafe fn receive(c: &AtomicUsize, d: *mut u32)
/*@
req [_]exists::<pair<i32, i32> >(pair(?g, ?h)) &*& [_]atomic_space(Mrel, Rel(c, g, h)) &*& [_]atomic_space(Mraw, Raw(d, g)) &*&
    [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
@*/
//@ ens [q]lifetime_token(k);
{
    let r;
    {
        /*@
        pred Pre() = [_]atomic_space(Mrel, Rel(c, g, h));
        pred Post(res: std::result::Result<usize, usize>) =
            match res { Result::Ok(v) => v == 1 &*& [1/2]ghost_cell::<i32>(g, 1), Result::Err(v) => true };
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::ra_cas_ghop(c, 1, 2, false, false, false, false, Pre, Post)() {
            open Pre();
            open_atomic_space(Mrel, Rel(c, g, h));
            open Rel(c, g, h)();
            assert std::sync::atomic::is_ra_cas_op(?op, _, _, _, _, ?P, ?Q);
            op();
            assert Q(?res);
            close Rel(c, g, h)();
            close_atomic_space(Mrel);
            close Post(res);
        };
        @*/
        //@ close Pre();
        r = c.compare_exchange(1, 2, Ordering::Relaxed, Ordering::Relaxed);
        //@ open Post(r);
    }
    match r {
        Ok(_) => {
            /*@
            {
                pred pre() = [_]atomic_space(Mraw, Raw(d, g)) &*& [1/2]ghost_cell::<i32>(g, 1);
                pred post() = *d |-> _;
                produce_lem_ptr_chunk atomic_block(pre, post)() {
                    open pre();
                    open_atomic_space(Mraw, Raw(d, g));
                    open Raw(d, g)();
                    merge_fractions ghost_cell::<i32>(g, _);
                    ghost_cell_mutate::<i32>(g, 2);
                    close Raw(d, g)();
                    close_atomic_space(Mraw);
                    leak [1/2]ghost_cell::<i32>(g, 2);
                    close post();
                } {
                    close pre();
                    perform_atomically();
                    open post();
                }
            }
            @*/
            *d = 42; // a plain write that races with the sender's
            //@ leak *d |-> _;
        }
        Err(_) => {}
    }
}

fn main() {}
