// The std specs that Ch28's `Ord::cmp` of big numbers uses (approved by Tony 2026-12-15 10:56):
// S5: `&a[..end]` on an array `[u64; 20]` or `[u8; 3]` panics unless `end <= N`; if it returns, the result starts where the
//     array starts and has length `end`; the caller's permission comes back unchanged, also if it panics.
// S8: `s.iter().cloned().rev()` on a slice of u64 or u8, and `cmp` of two of those: the caller shows that both slices'
//     elements are there (elems_alive), and gets that back. Nothing is said about the answer. None of them panics. Other
//     element types are refused.
// Paths after a panic are checked here. `&a[..n]` reborrows `a` (`-ignore_ref_creation`: this test is about the specs above).
// `s.iter()` asks for evidence that `s` is alive (std::slice::slice_alive, G338): half of the read permission is lent for the
// call and given back (the lemmas below, as in slice_iter_specs.rs).

/*@
lem lend_elems_or_empty<T>(p: *T, n: i32)
    req [?f]p[..n] |-> ?vs;
    ens [f/2]p[..n] |-> vs &*& [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
{
    match vs { nil => {} cons(v0, vs0) => {} }
    close [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
}

lem return_elems_or_empty<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& [?g]p[..n] |-> vs;
    ens [f + g]p[..n] |-> vs;
{
    open std::slice::elems_or_empty::<T>(p, n, vs);
    if n == 0 { close [f]array::<T>(p, 0, nil); }
}

lem lend_slice_alive<T>(l: *[T])
    req [?f](l as *T)[..l.len()] |-> ?vs;
    ens [f/2](l as *T)[..l.len()] |-> vs &*& std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
{
    lend_elems_or_empty(l as *T, l.len());
    close std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
}

lem return_slice_alive<T>(l: *[T])
    req std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(?f, ?vs)) &*& [?g](l as *T)[..l.len()] |-> vs;
    ens [f + g](l as *T)[..l.len()] |-> vs;
{
    open std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f, vs));
    return_elems_or_empty(l as *T, l.len());
}
@*/

unsafe fn prefix_u64(a: &[u64; 20], n: usize) -> usize
//@ req [?f](a as *u64)[..20] |-> ?vs &*& slice_ptr_valid::<u64>(a as *u64, 20) == true;
//@ ens [f](a as *u64)[..20] |-> vs &*& result == n &*& n <= 20;
//@ on_unwind_ens [f](a as *u64)[..20] |-> vs;
{
    let p = &a[..n];
    p.len()
}

unsafe fn prefix_u64_start(a: &[u64; 20], n: usize) -> *const u64
//@ req [?f](a as *u64)[..20] |-> ?vs &*& slice_ptr_valid::<u64>(a as *u64, 20) == true;
//@ ens [f](a as *u64)[..20] |-> vs &*& result == a as *u64;
//@ on_unwind_ens [f](a as *u64)[..20] |-> vs;
{
    let p = &a[..n];
    p as *const [u64] as *const u64
}

unsafe fn prefix_u8(a: &[u8; 3], n: usize) -> usize
//@ req [?f](a as *u8)[..3] |-> ?vs &*& slice_ptr_valid::<u8>(a as *u8, 3) == true;
//@ ens [f](a as *u8)[..3] |-> vs &*& result == n &*& n <= 3;
//@ on_unwind_ens [f](a as *u8)[..3] |-> vs;
{
    let p = &a[..n];
    p.len()
}

// A returned prefix need not be shorter than the array.
unsafe fn prefix_u64_short(a: &[u64; 20], n: usize) -> usize
//@ req [?f](a as *u64)[..20] |-> ?vs &*& slice_ptr_valid::<u64>(a as *u64, 20) == true;
//@ ens [f](a as *u64)[..20] |-> vs &*& result < 20; //~should_fail
//@ on_unwind_ens [f](a as *u64)[..20] |-> vs;
{
    let p = &a[..n];
    p.len()
}

// The indexing can panic.
unsafe fn prefix_u8_no_panic(a: &[u8; 3], n: usize) -> usize
//@ req [?f](a as *u8)[..3] |-> ?vs &*& slice_ptr_valid::<u8>(a as *u8, 3) == true;
//@ ens [f](a as *u8)[..3] |-> vs;
//@ on_unwind_ens false; //~should_fail
{
    let p = &a[..n];
    p.len()
}

// The indexing needs the elements.
unsafe fn prefix_u8_no_elems(a: &[u8; 3], n: usize) -> usize
//@ req slice_ptr_valid::<u8>(a as *u8, 3) == true;
//@ ens true;
//@ on_unwind_ens true;
{
    let p = &a[..n]; //~should_fail
    p.len()
}

unsafe fn rev_cmp_u64(a: &[u64], b: &[u64]) -> std::cmp::Ordering
//@ req [?f](a as *u64)[..a.len()] |-> ?va &*& [?g](b as *u64)[..b.len()] |-> ?vb;
//@ ens [f](a as *u64)[..a.len()] |-> va &*& [g](b as *u64)[..b.len()] |-> vb;
//@ on_unwind_ens false;
{
    //@ lend_slice_alive(a);
    let l = a.iter().cloned().rev();
    //@ return_slice_alive(a);
    //@ lend_slice_alive(b);
    let r = b.iter().cloned().rev();
    //@ return_slice_alive(b);
    //@ close std::slice::elems_alive::<u64>(a as *u64, a.len(), std::slice::ReadAccess(f, va));
    //@ close std::slice::elems_alive::<u64>(b as *u64, b.len(), std::slice::ReadAccess(g, vb));
    let o = l.cmp(r);
    //@ open std::slice::elems_alive::<u64>(a as *u64, a.len(), _);
    //@ open std::slice::elems_alive::<u64>(b as *u64, b.len(), _);
    o
}

unsafe fn rev_cmp_u8(a: &[u8], b: &[u8]) -> std::cmp::Ordering
//@ req [?f](a as *u8)[..a.len()] |-> ?va &*& [?g](b as *u8)[..b.len()] |-> ?vb;
//@ ens [f](a as *u8)[..a.len()] |-> va &*& [g](b as *u8)[..b.len()] |-> vb;
//@ on_unwind_ens false;
{
    //@ lend_slice_alive(a);
    let l = a.iter().cloned().rev();
    //@ return_slice_alive(a);
    //@ lend_slice_alive(b);
    let r = b.iter().cloned().rev();
    //@ return_slice_alive(b);
    //@ close std::slice::elems_alive::<u8>(a as *u8, a.len(), std::slice::ReadAccess(f, va));
    //@ close std::slice::elems_alive::<u8>(b as *u8, b.len(), std::slice::ReadAccess(g, vb));
    let o = l.cmp(r);
    //@ open std::slice::elems_alive::<u8>(a as *u8, a.len(), _);
    //@ open std::slice::elems_alive::<u8>(b as *u8, b.len(), _);
    o
}

// `cmp` needs the elements of both slices: here only those of `a` are shown to it. (Since G338, `b.iter()` itself needs
// evidence that `b` is alive, so the caller has `b`'s elements too, but does not show them to `cmp`.)
unsafe fn rev_cmp_u64_one_side(a: &[u64], b: &[u64]) -> std::cmp::Ordering
//@ req [?f](a as *u64)[..a.len()] |-> ?va &*& [?g](b as *u64)[..b.len()] |-> ?vb;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ lend_slice_alive(a);
    let l = a.iter().cloned().rev();
    //@ return_slice_alive(a);
    //@ lend_slice_alive(b);
    let r = b.iter().cloned().rev();
    //@ return_slice_alive(b);
    //@ close std::slice::elems_alive::<u64>(a as *u64, a.len(), std::slice::ReadAccess(f, va));
    l.cmp(r) //~should_fail
}

// Only u64 and u8: for another element type the contract is refused.
unsafe fn rev_cmp_i32(a: &[i32], b: &[i32]) -> std::cmp::Ordering
//@ req [?f](a as *i32)[..a.len()] |-> ?va &*& [?g](b as *i32)[..b.len()] |-> ?vb;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ lend_slice_alive(a);
    let l = a.iter().cloned().rev();
    //@ return_slice_alive(a);
    //@ lend_slice_alive(b);
    let r = b.iter().cloned().rev();
    //@ return_slice_alive(b);
    //@ close std::slice::elems_alive::<i32>(a as *i32, a.len(), std::slice::ReadAccess(f, va));
    //@ close std::slice::elems_alive::<i32>(b as *i32, b.len(), std::slice::ReadAccess(g, vb));
    l.cmp(r) //~should_fail
}

// Nothing is said about the answer.
unsafe fn rev_cmp_u8_equal(a: &[u8], b: &[u8]) -> std::cmp::Ordering
//@ req [?f](a as *u8)[..a.len()] |-> ?va &*& [?g](b as *u8)[..b.len()] |-> va;
//@ ens [f](a as *u8)[..a.len()] |-> va &*& [g](b as *u8)[..b.len()] |-> va &*& result == std::cmp::Ordering::Equal; //~should_fail
//@ on_unwind_ens false;
{
    //@ lend_slice_alive(a);
    let l = a.iter().cloned().rev();
    //@ return_slice_alive(a);
    //@ lend_slice_alive(b);
    let r = b.iter().cloned().rev();
    //@ return_slice_alive(b);
    //@ close std::slice::elems_alive::<u8>(a as *u8, a.len(), std::slice::ReadAccess(f, va));
    //@ close std::slice::elems_alive::<u8>(b as *u8, b.len(), std::slice::ReadAccess(g, va));
    let o = l.cmp(r);
    //@ open std::slice::elems_alive::<u8>(a as *u8, a.len(), _);
    //@ open std::slice::elems_alive::<u8>(b as *u8, b.len(), _);
    o
}

fn main() {}
