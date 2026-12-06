// verifast_options{ignore_unwind_paths}
#![feature(iter_advance_by)]
#![feature(trusted_random_access)]

// Std specs for `slice::Iter` (`as_slice`, `len`, `advance_by`), modelled by the slice that remains.

unsafe fn skip_two<'a>(xs: &'a [u8]) -> usize
//@ req 2 <= xs.len();
//@ ens result == xs.len() - 2;
{
    let mut it = xs.iter();
    let r = it.advance_by(2);
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let n = it.len();
    //@ end_ref_readonly(p);
    n
}

// Advancing past the end empties the iterator and reports an error.
unsafe fn skip_too_many<'a>(xs: &'a [u8]) -> bool
//@ req xs.len() == 1;
//@ ens result == false;
{
    let mut it = xs.iter();
    match it.advance_by(2) {
        Ok(_) => true,
        Err(_) => false,
    }
}

unsafe fn skip_two_unchecked<'a>(xs: &'a [u8])
//@ req 2 <= xs.len();
//@ ens true;
{
    let mut it = xs.iter();
    it.advance_by(2).unwrap_unchecked();
}

// `unwrap_unchecked` needs the advance to have succeeded.
unsafe fn skip_two_unchecked_short<'a>(xs: &'a [u8])
//@ req 1 <= xs.len();
//@ ens true;
{
    let mut it = xs.iter();
    it.advance_by(2).unwrap_unchecked(); //~should_fail
}

unsafe fn skip_two_wrong<'a>(xs: &'a [u8]) -> usize
//@ req 2 <= xs.len();
//@ ens result == xs.len(); //~should_fail
{
    let mut it = xs.iter();
    let r = it.advance_by(2);
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let n = it.len();
    //@ end_ref_readonly(p);
    n
}

unsafe fn second<'a>(it: &mut std::slice::Iter<'a, u8>) -> &'a u8
//@ req *it |-> ?i &*& i.as_slice().len() == 2;
//@ ens *it |-> i &*& result as *u8 == i.as_slice() as *u8 + 1;
{
    it.__iterator_get_unchecked(1)
}

unsafe fn third_of_two<'a>(it: &mut std::slice::Iter<'a, u8>) -> &'a u8
//@ req *it |-> ?i &*& i.as_slice().len() == 2;
//@ ens true;
{
    it.__iterator_get_unchecked(2) //~should_fail
}

fn main() {}
