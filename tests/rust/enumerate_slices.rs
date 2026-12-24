// `for (i, &x) in s.iter().enumerate()` on a slice (std/lib.rsspec, Ch28 H5), and `carrying_mul_add` on u64 and u8 (H6).
// The enumerate yields (count, address of the next element), once for each element, the count going up by one from 0; then
// None. The caller keeps the permission for the elements: next asks for a part of them and gives it back, with the element it
// points to split off, so that the pattern `&x` can read it. `carrying_mul_add` returns and says nothing about its result.
// Paths after a panic are checked here.

/*@
lem elems_snoc<T>(p: *T, c: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, c, ?w1) &*& [f](*(p + c) |-> ?x) &*& 0 <= c;
    ens [f]std::slice::elems_or_empty::<T>(p, c + 1, append(w1, cons(x, nil)));
{
    open [f]std::slice::elems_or_empty::<T>(p, c, w1);
    points_to_limits(p + c);
    close [f]array::<T>(p + c + 1, 0, nil);
    close [f]array::<T>(p + c, 1, cons(x, nil));
    if c != 0 { array_join(p); }
    close [f]std::slice::elems_or_empty::<T>(p, c + 1, append(w1, cons(x, nil)));
}

lem elems_or_empty_length<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& 0 <= n;
    ens [f]std::slice::elems_or_empty::<T>(p, n, vs) &*& length(vs) == n;
{
    open [f]std::slice::elems_or_empty::<T>(p, n, vs);
    close [f]std::slice::elems_or_empty::<T>(p, n, vs);
}
@*/

// Multiplies each element by its index and adds them up with carrying_mul_add (u64), as Ch28's `mul_digits` does.
unsafe fn weighted(s: &[u64]) -> u64
//@ req [?f]std::slice::elems_or_empty(s as *u64, s.len(), ?vs) &*& 0 <= s.len() &*& s.len() <= isize::MAX;
//@ ens [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
//@ on_unwind_ens false;
{
    let mut acc: u64 = 0;
    //@ let A = s as *u64;
    //@ elems_or_empty_length(A, s.len());
    //@ close std::slice::slice_alive(A, s.len(), std::slice::SliceRead(f/2, vs));
    //@ close [f/2]std::slice::elems_or_empty(A, 0, nil);
    for (i, &x) in s.iter().enumerate() {
        /*@
        req iter |-> ?e &*&
            std::iter::Enumerate_iter(e).as_slice() as *u64 == A + std::iter::Enumerate_count(e) &*&
            std::iter::Enumerate_iter(e).as_slice().len() == s.len() - std::iter::Enumerate_count(e) &*&
            0 <= std::iter::Enumerate_count(e) &*& std::iter::Enumerate_count(e) <= s.len() &*&
            [f/2]std::slice::elems_or_empty(A, std::iter::Enumerate_count(e), ?w1) &*&
            [f/2]std::slice::elems_or_empty(A + std::iter::Enumerate_count(e), s.len() - std::iter::Enumerate_count(e), ?w2) &*&
            append(w1, w2) == vs &*& length(w2) == s.len() - std::iter::Enumerate_count(e);
        ens iter |-> ?_ &*& [f/2]std::slice::elems_or_empty(A, s.len(), ?w1e) &*& [f/2]std::slice::elems_or_empty(A + s.len(), 0, ?w2e) &*&
            append(w1e, w2e) == vs;
        @*/
        //@ let c0 = std::iter::Enumerate_count(e);
        //@ assert i == c0;
        //@ assert x == head(w2);
        //@ match w2 { nil => {} cons(h0, t0) => {} }
        //@ elems_snoc(A, c0);
        //@ append_assoc(w1, cons(head(w2), nil), tail(w2));
        let (lo, _hi) = x.carrying_mul_add(i as u64, 0, acc);
        acc = lo;
    }
    //@ open [f/2]std::slice::elems_or_empty(A + s.len(), 0, w2e);
    //@ append_nil(w1e);
    //@ open std::slice::slice_alive(A, s.len(), _);
    acc
}

// The u8 spec, and both say nothing about the result.
fn mul_add_u8(a: u8, b: u8) -> u8 {
    let (lo, hi) = a.carrying_mul_add(b, 0, 0);
    //@ assert lo == (a * b) % 256; //~should_fail
    hi
}

fn mul_add_u64_says_nothing(a: u64) {
    let (lo, _) = a.carrying_mul_add(1, 0, 0);
    //@ assert lo == a; //~should_fail
}

// next asks for the elements (here they are all lent to iter()'s evidence, which is not given back).
unsafe fn next_without_elems(s: &[u64])
//@ req [?f]std::slice::elems_or_empty(s as *u64, s.len(), ?vs) &*& 0 < s.len() &*& s.len() <= isize::MAX;
//@ ens true;
{
    //@ close std::slice::slice_alive(s as *u64, s.len(), std::slice::SliceRead(f, vs));
    let mut it = s.iter().enumerate();
    let _ = it.next(); //~should_fail
    //@ leak std::slice::slice_alive(_, _, _);
}

// The first index is 0, not 1.
unsafe fn first_index(s: &[u64])
//@ req [?f]std::slice::elems_or_empty(s as *u64, s.len(), ?vs) &*& 0 < s.len() &*& s.len() <= isize::MAX;
//@ ens [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
{
    //@ close std::slice::slice_alive(s as *u64, s.len(), std::slice::SliceRead(f/2, vs));
    let mut it = s.iter().enumerate();
    //@ open std::slice::slice_alive(s as *u64, s.len(), _);
    //@ open [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
    //@ close [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
    match it.next() {
        Some((i, _x)) => {
            //@ assert i == 1; //~should_fail
        }
        None => {}
    }
}

// An empty slice gives None at once.
unsafe fn empty_gives_none(s: &[u64])
//@ req [?f]std::slice::elems_or_empty(s as *u64, s.len(), ?vs) &*& s.len() == 0;
//@ ens [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
{
    //@ close std::slice::slice_alive(s as *u64, s.len(), std::slice::SliceRead(f/2, vs));
    let mut it = s.iter().enumerate();
    //@ open std::slice::slice_alive(s as *u64, s.len(), _);
    match it.next() {
        Some(_) => {
            //@ assert false;
        }
        None => {}
    }
}

// ... and claiming it gives Some is refused.
unsafe fn empty_gives_some(s: &[u64])
//@ req [?f]std::slice::elems_or_empty(s as *u64, s.len(), ?vs) &*& s.len() == 0;
//@ ens [f]std::slice::elems_or_empty(s as *u64, s.len(), vs);
{
    //@ close std::slice::slice_alive(s as *u64, s.len(), std::slice::SliceRead(f/2, vs));
    let mut it = s.iter().enumerate();
    //@ open std::slice::slice_alive(s as *u64, s.len(), _);
    match it.next() {
        Some(_) => {}
        None => {
            //@ assert false; //~should_fail
        }
    }
}

fn main() {}
