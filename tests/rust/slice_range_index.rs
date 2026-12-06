// Range indexing of slices (`impl<T> Index<RangeTo<usize>> for [T]` etc. in the std spec, which the .rsspec
// parser and the function specialization resolver now accept): if the indexing returns (it panics
// otherwise), the result is the subslice.

fn prefix(s: &[u8], n: usize) -> usize
//@ req true;
//@ ens result == n &*& n <= s.len();
{
    let p = &s[..n];
    p.len()
}

unsafe fn suffix(s: &[u8], n: usize) -> *const u8
//@ req true;
//@ ens result == s as *u8 + n &*& n <= s.len();
{
    let p = &s[n..];
    p as *const [u8] as *const u8
}

fn middle(s: &[u8], a: usize, b: usize) -> usize
//@ req true;
//@ ens result == b - a &*& a <= b &*& b <= s.len();
{
    let p = &s[a..b];
    p.len()
}

// The subslice does not start at the slice's start.
unsafe fn suffix_wrong(s: &[u8], n: usize) -> *const u8
//@ req 0 < n;
//@ ens result == s as *u8; //~should_fail
{
    let p = &s[n..];
    p as *const [u8] as *const u8
}

fn main() {}
