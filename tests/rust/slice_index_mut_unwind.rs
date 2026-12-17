// `&mut s[..n]` and `&mut s[m..n]` panic if the range is out of bounds. The caller has the elements then too, and no more than before (G122).

unsafe fn prefix(s: &mut [u8], n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs;
//@ on_unwind_ens [f](s as *u8)[..s.len()] |-> vs;
{
    let _r = &mut s[..n];
}

unsafe fn middle(s: &mut [u8], m: usize, n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs;
//@ on_unwind_ens [f](s as *u8)[..s.len()] |-> vs;
{
    let _r = &mut s[m..n];
}

unsafe fn prefix_panics(s: &mut [u8], n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [f](s as *u8)[..s.len()] |-> vs;
//@ on_unwind_ens false; //~should_fail
{
    let _r = &mut s[..n];
}

unsafe fn middle_more_than_before(s: &mut [u8], m: usize, n: usize)
//@ req [1/2](s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [1/2](s as *u8)[..s.len()] |-> vs;
//@ on_unwind_ens (s as *u8)[..s.len()] |-> vs; //~should_fail
{
    let _r = &mut s[m..n];
}

fn main() {}
