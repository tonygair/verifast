// verifast_options{ignore_unwind_paths ignore_ref_creation}

// The specs of `[T]::get` (a position and a range), of range indexing of slices, of `[u8; 4]` and of strings, and of `str::chars`,
// `str::char_indices`, `Chars::as_str` and `CharIndices::as_str` ask for a read permission for the whole slice or string (G338). Before, they
// asked for nothing, so each call marked `freed` below was accepted.

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

// References to a byte that was freed.
unsafe fn freed_slice<'a>() -> &'a [u8]
//@ req true;
//@ ens result.len() == 1;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    p.write(65);
    let s: &[u8] = &*std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    s
}

unsafe fn freed_str<'a>() -> &'a str
//@ req true;
//@ ens result.len() == 1;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    p.write(65);
    let s: &str = std::str::from_utf8_unchecked(&*std::ptr::slice_from_raw_parts_mut(p, 1));
    dealloc(p, layout);
    s
}

// [T]::get with a position

unsafe fn get<T>(s: &[T], i: usize) -> bool
//@ req [?f]std::slice::elems_or_empty::<T>(s as *T, s.len(), ?vs);
//@ ens [f]std::slice::elems_or_empty::<T>(s as *T, s.len(), vs) &*& result == (i < s.len());
{
    match s.get(i) { None => false, Some(_) => true }
}

// Nothing is needed for an empty slice.
unsafe fn get_empty<T>(s: &[T], i: usize) -> bool
//@ req s.len() == 0;
//@ ens result == false;
{
    //@ close std::slice::elems_or_empty::<T>(s as *T, s.len(), nil);
    let r = match s.get(i) { None => false, Some(_) => true };
    //@ open std::slice::elems_or_empty::<T>(s as *T, s.len(), nil);
    r
}

unsafe fn get_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice();
    s.get(0); //~should_fail
}

unsafe fn get_too_few(s: &[u8])
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?vs &*& 1 < s.len();
//@ ens [f](s as *u8)[..s.len() - 1] |-> vs;
{
    s.get(0); //~should_fail
}

// The result gives no new access: the one permission for the element stays the caller's.
unsafe fn get_no_access(s: &[u8]) -> u8
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?vs) &*& 0 < s.len();
//@ ens [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs) &*& [_](*(s as *u8) |-> _); //~should_fail
{
    match s.get(0) { None => 0, Some(_) => 1 }
}

unsafe fn get_consistent(s: &[u8], i: usize)
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?vs);
//@ ens false; //~should_fail
{
    s.get(i);
    //@ leak [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
}

// [T]::get with a range

unsafe fn get_range<T>(s: &[T], a: usize, b: usize) -> bool
//@ req [?f]std::slice::elems_or_empty::<T>(s as *T, s.len(), ?vs);
//@ ens [f]std::slice::elems_or_empty::<T>(s as *T, s.len(), vs) &*& result == (a <= b && b <= s.len());
{
    match s.get(a..b) { None => false, Some(_) => true }
}

unsafe fn get_range_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice();
    s.get(0..1); //~should_fail
}

// Also if the range itself is readable.
unsafe fn get_range_too_few(s: &[u8])
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?vs &*& 1 < s.len();
//@ ens [f](s as *u8)[..s.len() - 1] |-> vs;
{
    s.get(0..1); //~should_fail
}

unsafe fn get_range_consistent(s: &[u8], a: usize, b: usize)
//@ req [?f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), ?vs);
//@ ens false; //~should_fail
{
    s.get(a..b);
    //@ leak [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
}

// Range indexing of a slice: the permission comes back cut at the bounds.

unsafe fn index_to<T>(s: &[T], n: usize) -> usize
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens [f](s as *T)[..n] |-> take(n, vs) &*& [f](s as *T + n)[..s.len() - n] |-> drop(n, vs) &*& result == n &*& n <= s.len();
{
    //@ close std::slice::whole_slice::<T>(s as *T, s.len(), std::slice::ReadPart(f, vs));
    let r = &s[..n];
    r.len()
}

unsafe fn index_to_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice();
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(1, nil)); //~should_fail
    let _r = &s[..1];
}

unsafe fn index_to_too_few(s: &[u8])
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?vs &*& 1 < s.len();
//@ ens true;
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, vs)); //~should_fail
    let _r = &s[..1];
}

unsafe fn index_to_consistent(s: &[u8], n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens false; //~should_fail
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, vs));
    let _r = &s[..n];
    //@ leak [f](s as *u8)[..n] |-> take(n, vs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, vs);
}

unsafe fn index_from<T>(s: &[T], n: usize) -> usize
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens [f](s as *T)[..n] |-> take(n, vs) &*& [f](s as *T + n)[..s.len() - n] |-> drop(n, vs) &*& result == s.len() - n &*& n <= s.len();
{
    //@ close std::slice::whole_slice::<T>(s as *T, s.len(), std::slice::ReadPart(f, vs));
    let r = &s[n..];
    r.len()
}

unsafe fn index_from_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice();
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(1, nil)); //~should_fail
    let _r = &s[0..];
}

unsafe fn index_from_too_few(s: &[u8])
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?vs &*& 1 < s.len();
//@ ens true;
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, vs)); //~should_fail
    let _r = &s[1..];
}

unsafe fn index_from_consistent(s: &[u8], n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens false; //~should_fail
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, vs));
    let _r = &s[n..];
    //@ leak [f](s as *u8)[..n] |-> take(n, vs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, vs);
}

unsafe fn index_range<T>(s: &[T], a: usize, b: usize) -> usize
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < s.len();
/*@
ens [f](s as *T)[..a] |-> take(a, vs) &*& [f](s as *T + a)[..b - a] |-> take(b - a, drop(a, vs)) &*&
    [f](s as *T + b)[..s.len() - b] |-> drop(b, vs) &*& result == b - a &*& a <= b &*& b <= s.len();
@*/
{
    let r = &s[a..b];
    r.len()
}

unsafe fn index_range_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice();
    let _r = &s[0..1]; //~should_fail
}

unsafe fn index_range_too_few(s: &[u8])
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?vs &*& 1 < s.len();
//@ ens true;
{
    let _r = &s[0..1]; //~should_fail
}

unsafe fn index_range_consistent(s: &[u8], a: usize, b: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len();
//@ ens false; //~should_fail
{
    let _r = &s[a..b];
    //@ leak [f](s as *u8)[..a] |-> take(a, vs) &*& [f](s as *u8 + a)[..b - a] |-> take(b - a, drop(a, vs)) &*& [f](s as *u8 + b)[..s.len() - b] |-> drop(b, vs);
}

// An empty slice has no memory, so indexing gives nothing but the facts about the result.
unsafe fn index_to_empty(s: &[u8]) -> usize
//@ req s.len() == 0;
//@ ens result == 0;
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, s.len(), nil);
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(1, nil));
    let r = (&s[..0]).len();
    //@ open std::slice::elems_or_empty::<u8>(s as *u8, s.len(), nil);
    r
}

unsafe fn index_to_empty_no_access(s: &[u8])
//@ req s.len() == 0;
//@ ens [_](s as *u8)[..1] |-> _; //~should_fail
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, s.len(), nil);
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(1, nil));
    let _r = &s[..0];
    //@ open std::slice::elems_or_empty::<u8>(s as *u8, s.len(), nil);
}

// Range indexing of a `[u8; 4]`

unsafe fn index_array(a: &[u8; 4], n: usize) -> usize
//@ req [?f](a as *u8)[..4] |-> ?vs;
//@ ens [f](a as *u8)[..0] |-> nil &*& [f](a as *u8)[..n] |-> take(n, vs) &*& [f](a as *u8 + n)[..4 - n] |-> drop(n, vs) &*& result == n &*& n <= 4;
{
    let r = &a[0..n];
    r.len()
}

unsafe fn index_array_no_permission(a: &[u8; 4])
//@ req true;
//@ ens true;
{
    let _r = &a[0..1]; //~should_fail
}

unsafe fn index_array_too_few(a: &[u8; 4])
//@ req [?f](a as *u8)[..3] |-> ?vs;
//@ ens true;
{
    let _r = &a[0..1]; //~should_fail
}

// Range indexing of a string. It also asks for valid UTF-8: if the bound is not on a char boundary, the panic message decodes the string.

unsafe fn str_from(s: &str, n: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..n] |-> take(n, bs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, bs) &*& result == s.len() - n &*& n <= s.len();
{
    let r = &s[n..];
    r.len()
}

unsafe fn str_from_freed()
//@ req true;
//@ ens true;
{
    let s = freed_str();
    let _r = &s[0..]; //~should_fail
}

unsafe fn str_from_too_few(s: &str)
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?bs &*& 1 < s.len();
//@ ens true;
{
    let _r = &s[1..]; //~should_fail
}

unsafe fn str_from_not_utf8(s: &str, n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens true;
{
    let _r = &s[n..]; //~should_fail
}

// The bytes F0 80: F0 starts a sequence of four bytes, and there are only two. `&s[1..]` was undefined behavior here.
unsafe fn str_from_f0_80(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0xF0, 0x80];
//@ ens true;
{
    let _r = &s[1..]; //~should_fail
}

unsafe fn str_to(s: &str, n: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..n] |-> take(n, bs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, bs) &*& result == n &*& n <= s.len();
{
    let r = &s[..n];
    r.len()
}

unsafe fn str_to_freed()
//@ req true;
//@ ens true;
{
    let s = freed_str();
    let _r = &s[..1]; //~should_fail
}

unsafe fn str_to_too_few(s: &str)
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?bs &*& 1 < s.len();
//@ ens true;
{
    let _r = &s[..1]; //~should_fail
}

unsafe fn str_to_not_utf8(s: &str, n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens true;
{
    let _r = &s[..n]; //~should_fail
}

unsafe fn str_to_f0_80(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0xF0, 0x80];
//@ ens true;
{
    let _r = &s[..1]; //~should_fail
}

// chars, char_indices and as_str. They ask for valid UTF-8 too, as every function on `str` may.

unsafe fn chars_not_utf8(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens true;
{
    s.chars(); //~should_fail
}

unsafe fn char_indices_not_utf8(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens true;
{
    s.char_indices(); //~should_fail
}

unsafe fn chars_as_str_not_utf8<'a>(it: std::str::Chars<'a>)
//@ req [?f](it.as_str() as *u8)[..it.as_str().len()] |-> ?bs;
//@ ens true;
{
    it.as_str(); //~should_fail
}

unsafe fn char_indices_as_str_not_utf8<'a>(it: std::str::CharIndices<'a>)
//@ req [?f](it.as_str() as *u8)[..it.as_str().len()] |-> ?bs;
//@ ens true;
{
    it.as_str(); //~should_fail
}

unsafe fn chars_as_str(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let it = s.chars();
    it.as_str().len()
}

unsafe fn chars_freed()
//@ req true;
//@ ens true;
{
    let s = freed_str();
    s.chars(); //~should_fail
}

unsafe fn chars_too_few(s: &str)
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?bs &*& 1 < s.len();
//@ ens [f](s as *u8)[..s.len() - 1] |-> bs;
{
    s.chars(); //~should_fail
}

unsafe fn char_indices_as_str(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let it = s.char_indices();
    it.as_str().len()
}

unsafe fn char_indices_freed()
//@ req true;
//@ ens true;
{
    let s = freed_str();
    s.char_indices(); //~should_fail
}

unsafe fn char_indices_too_few(s: &str)
//@ req [?f](s as *u8)[..s.len() - 1] |-> ?bs &*& 1 < s.len();
//@ ens [f](s as *u8)[..s.len() - 1] |-> bs;
{
    s.char_indices(); //~should_fail
}

// The iterator is still there, but the string isn't.
unsafe fn chars_as_str_freed()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    p.write(65);
    let s: &str = std::str::from_utf8_unchecked(&*std::ptr::slice_from_raw_parts_mut(p, 1));
    //@ close array::<u8>(p + 1, 0, nil);
    //@ close array::<u8>(p, 1, _);
    let it = s.chars();
    //@ open array::<u8>(p, 1, _);
    //@ open array::<u8>(p + 1, 0, _);
    dealloc(p, layout);
    it.as_str(); //~should_fail
}

unsafe fn char_indices_as_str_freed()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    p.write(65);
    let s: &str = std::str::from_utf8_unchecked(&*std::ptr::slice_from_raw_parts_mut(p, 1));
    //@ close array::<u8>(p + 1, 0, nil);
    //@ close array::<u8>(p, 1, _);
    let it = s.char_indices();
    //@ open array::<u8>(p, 1, _);
    //@ open array::<u8>(p + 1, 0, _);
    dealloc(p, layout);
    it.as_str(); //~should_fail
}

fn main() {}
