// SOUNDNESS (G195). Atomic<usize> has specs for SeqCst only. The specs for weaker orderings (G64) were withdrawn: nothing stopped a proof from
// moving memory between threads through an atomic space with Relaxed steps, so programs with a data race were accepted. See
// atomic_race_raw.rs and atomic_race_mixed.rs, which must be refused.
use std::sync::atomic::{AtomicUsize, Ordering};

unsafe fn relaxed_add(c: &AtomicUsize)
//@ req [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens true;
{
    c.fetch_add(1, Ordering::Relaxed); //~should_fail
}

unsafe fn release_sub(c: &AtomicUsize, order: Ordering)
//@ req order != std::sync::atomic::Ordering::SeqCst &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens true;
{
    c.fetch_sub(1, order); //~should_fail
}

unsafe fn weak_load(c: &AtomicUsize, order: Ordering)
//@ req order != std::sync::atomic::Ordering::SeqCst &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens true;
{
    c.load(order); //~should_fail
}

unsafe fn weak_compare_exchange(c: &AtomicUsize, order: Ordering)
//@ req order != std::sync::atomic::Ordering::SeqCst &*& [_]frac_borrow(?k, ref_initialized_(c)) &*& [?q]lifetime_token(k);
//@ ens true;
{
    let _ = c.compare_exchange(0, 1, order, Ordering::Relaxed); //~should_fail
}

// An ordering that is not Relaxed need not be SeqCst. (VeriFast 26.10 accepts this: its list of orderings has only those two.)
unsafe fn not_relaxed_is_not_seqcst(order: Ordering)
//@ req true;
//@ ens true;
{
    match order {
        Ordering::Relaxed => {}
        _ => {
            //@ assert order == std::sync::atomic::Ordering::SeqCst; //~should_fail
        }
    }
}

fn main() {}
