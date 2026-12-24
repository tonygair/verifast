// verifast_options{ignore_unwind_paths}

// The specs of `&mut s[..n]`, `&mut s[m..n]`, is_empty, last_mut, iterating over `&mut [T]`, and u64::checked_add and checked_sub
// (G122, G178). Those that take a `&mut [T]` ask for the elements and a valid address. They give no more permission than the caller had.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};

unsafe fn prefix<'a>(s: &'a mut [u8], n: usize) -> &'a mut [u8]
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& n <= s.len() &*& result as *u8 == s as *u8 &*& result.len() == n;
{
    &mut s[..n]
}

unsafe fn prefix_no_elements(s: &mut [u8])
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    let _r = &mut s[..1]; //~should_fail
}

unsafe fn prefix_address_not_valid(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    let _r = &mut s[..1]; //~should_fail
}

unsafe fn prefix_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    let _r = &mut (&mut *s)[..1]; //~should_fail
}

unsafe fn prefix_read_only(s: &mut [u8])
//@ req [1/2](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    let r = &mut s[..1];
    //@ open array(s as *u8, _, _);
    r[0] = 1; //~should_fail
}

unsafe fn middle<'a>(s: &'a mut [u8], m: usize, n: usize) -> &'a mut [u8]
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& m <= n &*& n <= s.len() &*& result as *u8 == s as *u8 + m &*& result.len() == n - m;
{
    &mut s[m..n]
}

unsafe fn middle_wrong<'a>(s: &'a mut [u8], m: usize, n: usize) -> &'a mut [u8]
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& result.len() == n; //~should_fail
{
    &mut s[m..n]
}

unsafe fn middle_no_elements(s: &mut [u8])
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    let _r = &mut s[0..1]; //~should_fail
}

unsafe fn middle_address_not_valid(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    let _r = &mut s[0..1]; //~should_fail
}

unsafe fn middle_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    let _r = &mut (&mut *s)[0..1]; //~should_fail
}

unsafe fn empty<'a>(s: &'a [u8]) -> bool
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, s);
//@ ens [q]lifetime_token('a) &*& result == (s.len() == 0);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q));
    let r = s.is_empty();
    //@ open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    r
}

unsafe fn last<'a>(s: &'a mut [u8]) -> bool
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& result == (s.len() != 0);
{
    match s.last_mut() {
        Some(_) => true,
        None => false,
    }
}

unsafe fn set_last(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& s.len() == 1 &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..1] |-> cons(7, nil);
{
    match s.last_mut() {
        Some(r) => {
            //@ open array(s as *u8, 1, _);
            //@ open array(s as *u8 + 1, 0, _);
            *r = 7;
            //@ close array(s as *u8 + 1, 0, nil);
            //@ close array(s as *u8, 1, _);
        }
        None => {}
    }
}

unsafe fn last_no_elements(s: &mut [u8])
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    s.last_mut(); //~should_fail
}

unsafe fn last_address_not_valid(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    s.last_mut(); //~should_fail
}

unsafe fn last_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    (&mut *s).last_mut(); //~should_fail
}

unsafe fn first_is_none<'a>(s: &'a mut [u8]) -> bool
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& result == (s.len() == 0);
{
    let mut it = IntoIterator::into_iter(s);
    match Iterator::next(&mut it) {
        Some(_) => false,
        None => true,
    }
}

// The caller can write to the element that it got, and go on with the others.
unsafe fn set_two(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& s.len() == 2 &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..2] |-> cons(7, cons(8, nil));
{
    let mut it = IntoIterator::into_iter(s);
    let a = Iterator::next(&mut it);
    //@ open array(s as *u8, 2, _);
    let b = Iterator::next(&mut it);
    //@ open array(s as *u8 + 1, 1, _);
    //@ open array(s as *u8 + 2, 0, _);
    match a { Some(x) => { *x = 7; } None => {} }
    match b { Some(x) => { *x = 8; } None => {} }
    //@ close array(s as *u8 + 2, 0, nil);
    //@ close array(s as *u8 + 1, 1, _);
    //@ close array(s as *u8, 2, _);
}

unsafe fn second_is_none_wrong<'a>(s: &'a mut [u8]) -> bool
//@ req (s as *u8)[..s.len()] |-> ?vs &*& s.len() == 2 &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..2] |-> vs &*& result == true; //~should_fail
{
    let mut it = IntoIterator::into_iter(s);
    Iterator::next(&mut it);
    //@ open array(s as *u8, 2, _);
    let r = match Iterator::next(&mut it) {
        Some(_) => false,
        None => true,
    };
    //@ close array(s as *u8, 2, _);
    r
}

unsafe fn into_iter_no_elements(s: &mut [u8])
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    IntoIterator::into_iter(s); //~should_fail
}

unsafe fn into_iter_address_not_valid(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    IntoIterator::into_iter(s); //~should_fail
}

unsafe fn into_iter_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    dealloc(p, layout);
    IntoIterator::into_iter(&mut *s); //~should_fail
}

// The memory is gone when the iterator makes a reference to it.
unsafe fn next_no_elements<'a>(mut it: std::slice::IterMut<'a, u8>)
//@ req std::slice::IterMut_len(it) == 1;
//@ ens true;
{
    Iterator::next(&mut it); //~should_fail
}

unsafe fn next_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() { handle_alloc_error(layout) }
    //@ open array_(p, _, _);
    *p = 1;
    let s = std::ptr::slice_from_raw_parts_mut(p, 1);
    //@ close array(p + 1, 0, nil);
    //@ close array(p, 1, cons(1, nil));
    let mut it = IntoIterator::into_iter(&mut *s);
    //@ open array(p, 1, _);
    //@ open array(p + 1, 0, _);
    //@ close array_(p, 1, _);
    dealloc(p, layout);
    Iterator::next(&mut it); //~should_fail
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
