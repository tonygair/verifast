// Range indexing of slices (`impl<T> Index<RangeTo<usize>> for [T]` etc. in the std spec, which the .rsspec
// parser and the function specialization resolver now accept): if the indexing returns (it panics
// otherwise), the result is the subslice. The caller needs a read permission for the slice, and gets it back cut at
// the bounds (G338; see slice_str_alive.rs).

unsafe fn prefix(s: &[u8], n: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
//@ ens [f](s as *u8)[..n] |-> take(n, bs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, bs) &*& result == n &*& n <= s.len();
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, bs));
    let p = &s[..n];
    p.len()
}

unsafe fn suffix(s: &[u8], n: usize) -> *const u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
//@ ens [f](s as *u8)[..n] |-> take(n, bs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, bs) &*& result == s as *u8 + n &*& n <= s.len();
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, bs));
    let p = &s[n..];
    p as *const [u8] as *const u8
}

unsafe fn middle(s: &[u8], a: usize, b: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
/*@
ens [f](s as *u8)[..a] |-> take(a, bs) &*& [f](s as *u8 + a)[..b - a] |-> take(b - a, drop(a, bs)) &*& [f](s as *u8 + b)[..s.len() - b] |-> drop(b, bs) &*&
    result == b - a &*& a <= b &*& b <= s.len();
@*/
{
    let p = &s[a..b];
    p.len()
}

// The subslice does not start at the slice's start.
unsafe fn suffix_wrong(s: &[u8], n: usize) -> *const u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len() &*& 0 < n;
//@ ens [f](s as *u8)[..n] |-> take(n, bs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, bs) &*& result == s as *u8; //~should_fail
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, bs));
    let p = &s[n..];
    p as *const [u8] as *const u8
}

fn main() {}
