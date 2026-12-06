use std::ptr::NonNull;

unsafe fn slice(p: *const [u8]) -> NonNull<[u8]>
//@ req p as usize != 0;
//@ ens result.as_ptr() == p;
{
    unsafe { std::mem::transmute::<*const [u8], NonNull<[u8]>>(p) }
}

// The length of a slice pointer says nothing about its address.
unsafe fn slice_maybe_null(p: *const [u8]) -> NonNull<[u8]>
//@ req p.len() == 3;
//@ ens true;
{
    unsafe { std::mem::transmute::<*const [u8], NonNull<[u8]>>(p) } //~should_fail
}

unsafe fn null() -> NonNull<u8>
//@ req true;
//@ ens true;
{
    let p = 0usize as *const u8;
    unsafe { std::mem::transmute::<*const u8, NonNull<u8>>(p) } //~should_fail
}

unsafe fn addr_of_slice(p: *const [u8]) -> usize
//@ req true;
//@ ens result == p as usize;
{
    p.addr()
}

// Pointers with equal addresses can differ in provenance.
unsafe fn addr_is_not_the_pointer(p: *const u8, q: *const u8)
//@ req p as usize == q as usize;
//@ ens p == q; //~should_fail
{
    let a = p.addr();
    let b = q.addr();
}

fn main() {}
