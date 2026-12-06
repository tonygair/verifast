// verifast_options{ignore_unwind_paths}

// The specs of `&mut s[..n]`, `&mut s[m..n]`, is_empty, last_mut, iterating over `&mut [T]`, and u64::checked_add and checked_sub
// (G122, G178)

unsafe fn prefix<'a>(s: &'a mut [u8], n: usize) -> &'a mut [u8]
//@ req true;
//@ ens n <= s.len() &*& result as *u8 == s as *u8 &*& result.len() == n;
{
    &mut s[..n]
}

unsafe fn middle<'a>(s: &'a mut [u8], m: usize, n: usize) -> &'a mut [u8]
//@ req true;
//@ ens m <= n &*& n <= s.len() &*& result as *u8 == s as *u8 + m &*& result.len() == n - m;
{
    &mut s[m..n]
}

unsafe fn middle_wrong<'a>(s: &'a mut [u8], m: usize, n: usize) -> &'a mut [u8]
//@ req true;
//@ ens result.len() == n; //~should_fail
{
    &mut s[m..n]
}

unsafe fn empty<'a>(s: &'a [u8]) -> bool
//@ req true;
//@ ens result == (s.len() == 0);
{
    s.is_empty()
}

unsafe fn last<'a>(s: &'a mut [u8]) -> bool
//@ req true;
//@ ens result == (s.len() != 0);
{
    match s.last_mut() {
        Some(_) => true,
        None => false,
    }
}

unsafe fn first_is_none<'a>(s: &'a mut [u8]) -> bool
//@ req true;
//@ ens result == (s.len() == 0);
{
    let mut it = IntoIterator::into_iter(s);
    match Iterator::next(&mut it) {
        Some(_) => false,
        None => true,
    }
}

unsafe fn second_is_none_wrong<'a>(s: &'a mut [u8]) -> bool
//@ req true;
//@ ens result == (s.len() == 0); //~should_fail
{
    let mut it = IntoIterator::into_iter(s);
    Iterator::next(&mut it);
    match Iterator::next(&mut it) {
        Some(_) => false,
        None => true,
    }
}

unsafe fn add(x: u64, y: u64) -> bool
//@ req true;
//@ ens result == (x + y <= u64::MAX);
{
    x.checked_add(y).is_some()
}

unsafe fn sub_wrong(x: u64, y: u64) -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    x.checked_sub(y).is_some()
}

fn main() {}
