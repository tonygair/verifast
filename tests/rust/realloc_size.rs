// realloc: the new size, rounded up to the alignment, must not be more than isize::MAX (G311).
use std::alloc::{alloc, dealloc, realloc, Layout};

unsafe fn huge()
//@ req true;
//@ ens true;
{
    let l = Layout::new::<u64>();
    let p = alloc(l);
    if p.is_null() { std::process::abort(); }
    //@ close array::<u8>(p, 0, nil);
    let q = realloc(p, l, 0xffff_ffff_ffff_fff0); //~should_fail
    if q.is_null() {
        //@ open array::<u8>(p, 0, nil);
        dealloc(p, l);
    } else {
        //@ assert false;
        *(8 as *mut u8) = 1;
    }
}

// isize::MAX itself is too large for alignment 8: rounded up, it is isize::MAX + 1.
unsafe fn rounded_up_too_large()
//@ req true;
//@ ens true;
{
    let l = Layout::from_size_align_unchecked(8, 8);
    let p = alloc(l);
    if p.is_null() { std::process::abort(); }
    //@ close array::<u8>(p, 0, nil);
    let q = realloc(p, l, 0x7fff_ffff_ffff_ffff); //~should_fail
    std::process::abort();
}

unsafe fn small()
//@ req true;
//@ ens true;
{
    let l = Layout::from_size_align_unchecked(8, 8);
    let p = alloc(l);
    if p.is_null() { std::process::abort(); }
    //@ close array::<u8>(p, 0, nil);
    //@ div_rem_nonneg(isize::MAX, l.align());
    let q = realloc(p, l, 4096);
    if q.is_null() {
        //@ open array::<u8>(p, 0, nil);
        dealloc(p, l);
    } else {
        std::process::abort();
    }
}

fn main() {}
