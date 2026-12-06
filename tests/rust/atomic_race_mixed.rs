// G195, second form: the Relaxed steps move ONLY ghost state (which an "objective" space would allow). The memory goes through an ordinary atomic
// space, which each thread opens with a SeqCst step on its own private counter.
//   send:    *d = 41; x.fetch_add(0, SeqCst) [park *d in Raw]; c.fetch_add(1, Relaxed) [pass the ghost ticket]
//   receive: c.compare_exchange(1, 2, Relaxed, Relaxed) [get the ghost ticket]; y.fetch_add(0, SeqCst) [take *d out of Raw]; *d = 42
// x is used only by the sender and y only by the receiver, so neither SeqCst step synchronizes with anything in the other thread, and the Relaxed
// steps don't either. The two plain writes to *d race. This MUST be refused.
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

// Ordinary space. g == 1: the memory is here, for whoever has the other half of g.
pred_ctor Raw(d: *u32, g: i32)() = [1/2]ghost_cell::<i32>(g, ?st) &*& if st == 1 { *d |-> _ } else { true };

// Only ghost state and the counter.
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

unsafe fn send(c: &AtomicUsize, x: &AtomicUsize, d: *mut u32)
/*@
req [_]exists::<pair<i32, i32> >(pair(?g, ?h)) &*& [_]atomic_space(Mrel, Rel(c, g, h)) &*& [_]atomic_space(Mraw, Raw(d, g)) &*&
    [1/2]ghost_cell::<bool>(h, false) &*& [1/2]ghost_cell::<i32>(g, 0) &*& *d |-> _ &*&
    std::sync::atomic::AtomicUsize(x, ?vx) &*& [_]frac_borrow(?k, ref_initialized_(x)) &*&
    [_]frac_borrow(k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
@*/
//@ ens [q]lifetime_token(k) &*& std::sync::atomic::AtomicUsize(x, _);
{
    *d = 41; // a plain write
    {
        /*@
        pred Pre() = [_]atomic_space(Mraw, Raw(d, g)) &*& [1/2]ghost_cell::<i32>(g, 0) &*& *d |-> _ &*& std::sync::atomic::AtomicUsize(x, vx);
        pred Post(r: usize) = [1/2]ghost_cell::<i32>(g, 1) &*& std::sync::atomic::AtomicUsize(x, _);
        @*/
        /*@
        produce_lem_ptr_chunk std::sync::atomic::AtomicUsize_fetch_add_ghop(x, 0, Pre, Post)() {
            open Pre();
            assert std::sync::atomic::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
            op();
            assert Q(?v0);
            open_atomic_space(Mraw, Raw(d, g));
            open Raw(d, g)();
            merge_fractions ghost_cell::<i32>(g, _);
            ghost_cell_mutate::<i32>(g, 1);
            close Raw(d, g)();
            close_atomic_space(Mraw);
            close Post(v0);
        };
        @*/
        //@ close Pre();
        x.fetch_add(0, Ordering::SeqCst);
        //@ open Post(_);
    }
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

unsafe fn receive(c: &AtomicUsize, y: &AtomicUsize, d: *mut u32)
/*@
req [_]exists::<pair<i32, i32> >(pair(?g, ?h)) &*& [_]atomic_space(Mrel, Rel(c, g, h)) &*& [_]atomic_space(Mraw, Raw(d, g)) &*&
    std::sync::atomic::AtomicUsize(y, ?vy) &*& [_]frac_borrow(?k, ref_initialized_(y)) &*&
    [_]frac_borrow(k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
@*/
//@ ens [q]lifetime_token(k) &*& std::sync::atomic::AtomicUsize(y, _);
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
            {
                /*@
                pred Pre2() = [_]atomic_space(Mraw, Raw(d, g)) &*& [1/2]ghost_cell::<i32>(g, 1) &*& std::sync::atomic::AtomicUsize(y, vy);
                pred Post2(v: usize) = *d |-> _ &*& std::sync::atomic::AtomicUsize(y, _);
                @*/
                /*@
                produce_lem_ptr_chunk std::sync::atomic::AtomicUsize_fetch_add_ghop(y, 0, Pre2, Post2)() {
                    open Pre2();
                    assert std::sync::atomic::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?v0);
                    open_atomic_space(Mraw, Raw(d, g));
                    open Raw(d, g)();
                    merge_fractions ghost_cell::<i32>(g, _);
                    ghost_cell_mutate::<i32>(g, 2);
                    close Raw(d, g)();
                    close_atomic_space(Mraw);
                    leak [1/2]ghost_cell::<i32>(g, 2);
                    close Post2(v0);
                };
                @*/
                //@ close Pre2();
                y.fetch_add(0, Ordering::SeqCst);
                //@ open Post2(_);
            }
            *d = 42; // a plain write that races with the sender's
            //@ leak *d |-> _;
        }
        Err(_) => {}
    }
}

fn main() {}
