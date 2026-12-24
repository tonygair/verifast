// Specs in `impl<T> [T]` (now accepted by the .rsspec parser): `[T]::get` and `[T]::get_unchecked` with a
// `usize` index, and `[T]::iter`. Reading through the returned reference needs the element's points-to
// chunk, split off the slice's array chunk. The call itself needs the whole slice (G338): half of the permission for each.

/*@

pred elem_rest(p: *u8, n: i32, i: i32, f: real, vs: list<u8>) =
    [f]p[..i] |-> take(i, vs) &*& [f](p + i + 1)[..n - i - 1] |-> drop(i + 1, vs) &*& length(vs) == n;

lem split_n(p: *u8, n: i32, i: i32)
    req [?f]p[..n] |-> ?vs &*& 0 <= i &*& i <= n;
    ens [f]p[..i] |-> take(i, vs) &*& [f](p + i)[..n - i] |-> drop(i, vs);
{
    array_split(p, i);
}

lem join_n(p: *u8, c1: i32, c2: i32)
    req [?f]p[..c1] |-> ?vs1 &*& [f](p + c1)[..c2] |-> ?vs2;
    ens [f]p[..c1 + c2] |-> append(vs1, vs2);
{
    array_join(p);
}

lem open_elem(p: *u8, n: i32, i: i32)
    req [?f]p[..n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [f/2]p[..n] |-> vs &*& [f/2](*(p + i) |-> nth(i, vs)) &*& elem_rest(p, n, i, f/2, vs);
{
    split_n(p, n, i);
    drop_n_plus_one(i, vs);
    open [f]array::<u8>(p + i, n - i, drop(i, vs));
    close elem_rest(p, n, i, f/2, vs);
    close [f/2]array::<u8>(p + i, n - i, cons(nth(i, vs), drop(i + 1, vs)));
    join_n(p, i, n - i);
    append_take_drop_n(vs, i);
}

lem close_elem(p: *u8, n: i32, i: i32)
    req [?h]p[..n] |-> ?vs &*& [h](*(p + i) |-> nth(i, vs)) &*& elem_rest(p, n, i, h, vs) &*& 0 <= i &*& i < n;
    ens [2*h]p[..n] |-> vs;
{
    open elem_rest(p, n, i, h, vs);
    close [h]array::<u8>(p + i, n - i, cons(nth(i, vs), drop(i + 1, vs)));
    join_n(p, i, n - i);
    drop_n_plus_one(i, vs);
    append_take_drop_n(vs, i);
    merge_fractions array::<u8>(p, n, _);
}

@*/

unsafe fn get_or_zero(s: &[u8], i: usize) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& if i < s.len() { result == nth(i, bs) } else { result == 0 };
{
    if i < s.len() {
        //@ open_elem(s as *u8, s.len(), i);
        let r = match s.get(i) {
            Some(&b) => b,
            None => 0,
        };
        //@ close_elem(s as *u8, s.len(), i);
        r
    } else {
        match s.get(i) {
            Some(&b) => b,
            None => 0,
        }
    }
}

unsafe fn get_unchecked_first(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == nth(0, bs);
{
    //@ open array::<u8>(s as *u8, _, _);
    let r = *s.get_unchecked(0);
    //@ close [f]array::<u8>(s as *u8, s.len(), bs);
    r
}

fn iter_len<'a>(s: &'a [u8]) -> usize
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, s);
//@ ens [q]lifetime_token('a) &*& result == s.len();
//@ on_unwind_ens [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q));
    let _it = s.iter();
    //@ open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    s.len()
}

// get_unchecked requires the index to be in bounds.
unsafe fn get_unchecked_oob(s: &[u8]) -> *const u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    s.get_unchecked(s.len()) //~should_fail
}

// get returns None out of bounds.
unsafe fn get_oob(s: &[u8], i: usize) -> bool
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?bs) &*& i == s.len();
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), bs) &*& result == true; //~should_fail
{
    s.get(i).is_some()
}

fn main() {}
