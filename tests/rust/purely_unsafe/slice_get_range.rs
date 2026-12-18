// verifast_options{ignore_ref_creation}

// Tests for the specs of `[T]::get` with a `Range<usize>` (a specialization of the generic `get`
// spec for this index type) and of `[u8; 4]` range indexing (a trait impl spec whose self type is an
// array) in bin/rust/std/lib.rsspec. The caller needs a read permission for the whole slice (G338; see slice_str_alive.rs).

unsafe fn sub(s: &[u8], a: usize, b: usize) -> usize
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?bs);
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), bs) &*& if a <= b && b <= s.len() { result == b - a } else { result == usize::MAX };
{
    match s.get(a..b) {
        Some(r) => r.len(),
        None => usize::MAX,
    }
}

unsafe fn sub_start(s: &[u8], a: usize, b: usize) -> *const u8
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?bs) &*& a <= b &*& b <= s.len();
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), bs) &*& result == s as *u8 + a;
{
    match s.get(a..b) {
        Some(r) => r as *const [u8] as *const u8,
        None => std::ptr::null(),
    }
}

// `get` with a range returns None when out of bounds; it does not clamp.
unsafe fn sub_wrong(s: &[u8], a: usize, b: usize) -> usize
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?bs) &*& a <= b;
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), bs) &*& result == b - a; //~should_fail
{
    match s.get(a..b) {
        Some(r) => r.len(),
        None => 0,
    }
}

// The usize index form is unchanged.
unsafe fn elem(s: &[u8], i: usize) -> bool
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?bs);
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), bs) &*& result == (i < s.len());
{
    s.get(i).is_some()
}

// `a[0..n]` reborrows `*a` first; that asks for the array's share and a token (see array_shared_reborrow.rs).
unsafe fn prefix_of_array<'a>(a: &'a [u8; 4], n: usize) -> &'a [u8]
//@ req [?q]lifetime_token('a) &*& [_]array_share::<u8>('a, ?t, a as *u8, 4) &*& [?f](a as *u8)[..4] |-> ?bs;
/*@
ens [q]lifetime_token('a) &*& n <= 4 &*& result as *u8 == a as *u8 &*& result.len() == n &*&
    [f](a as *u8)[..0] |-> nil &*& [f](a as *u8)[..n] |-> take(n, bs) &*& [f](a as *u8 + n)[..4 - n] |-> drop(n, bs);
@*/
{
    &a[0..n]
}

unsafe fn prefix_of_array_wrong<'a>(a: &'a [u8; 4], n: usize) -> &'a [u8]
//@ req [?q]lifetime_token('a) &*& [_]array_share::<u8>('a, ?t, a as *u8, 4) &*& [?f](a as *u8)[..4] |-> ?bs;
//@ ens [q]lifetime_token('a) &*& result.len() == n + 1; //~should_fail
{
    &a[0..n]
}

fn main() {}
