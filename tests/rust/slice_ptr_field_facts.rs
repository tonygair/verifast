struct C { v: *mut [u8], w: *mut [u8] }

unsafe fn get(c: *mut C) -> *mut [u8]
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& result == v;
{
    unsafe { (*c).v }
}

unsafe fn not_nonnull(c: *mut C)
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& v as usize != 0; //~should_fail
{
}

unsafe fn len_not_bounded(c: *mut C)
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& v.len() <= isize::MAX; //~should_fail
{
}

unsafe fn consistent(c: *mut C)
//@ req (*c).v |-> ?v &*& (*c).w |-> ?w;
//@ ens false; //~should_fail
{
}

// Owning a `*mut [T]` is trivial: a safe function can return one, but not access the elements.
pub fn own(v: *mut [u8]) -> *mut [u8] {
    v
}

pub fn own_gives_no_elements(v: *mut [u8]) -> u8 {
    unsafe { *(v as *mut u8) } //~should_fail
}

fn main() {}
