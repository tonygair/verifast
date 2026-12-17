// AtomicUsize::from_ptr needs a pointer to memory that the caller owns, so not null (G312).
use std::sync::atomic::AtomicUsize;

unsafe fn from_null()
//@ req true;
//@ ens true;
{
    //@ div_rem_nonneg_unique(0, std::mem::size_of::<usize>(), 0, 0);
    let _r = AtomicUsize::from_ptr(0 as *mut usize); //~should_fail
}

unsafe fn from_dangling(p: *mut usize)
//@ req p as usize != 0 &*& p as usize % std::mem::size_of::<usize>() == 0;
//@ ens true;
{
    let _r = AtomicUsize::from_ptr(p); //~should_fail
}

unsafe fn from_misaligned(p: *mut usize)
//@ req *p |-> ?v &*& p as usize % std::mem::size_of::<usize>() == 1;
//@ ens *p |-> v;
{
    let _r = AtomicUsize::from_ptr(p); //~should_fail
}

unsafe fn from_owned(p: *mut usize)
//@ req *p |-> ?v &*& p as usize % std::mem::size_of::<usize>() == 0;
//@ ens *p |-> v;
{
    let _r = AtomicUsize::from_ptr(p);
}

fn main() {}
