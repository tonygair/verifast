// Approved by Tony 2026-12-07 23:30 (Ch18). With -track_ref_mut, the `&mut` that rustc makes for `&mut []` isn't tracked. It borrows an empty array in a constant of rustc's own (a
// promoted constant), so there is no permission to move, and a proof can't have a chunk for it. Every other `&mut` to an empty array is tracked.
// Run with -track_ref_mut -ignore_unwind_paths -allow_should_fail -allow_dead_code.

struct S<T> { v: *mut [T], n: usize }

unsafe fn clear<T>(s: *mut S<T>)
//@ req (*s).v |-> _;
//@ ens (*s).v |-> ?v &*& v.len() == 0;
{
    unsafe { (*s).v = &mut []; }
}

// Not for a type without a parameter, such as `&mut [] as *mut [u32; 0]`: rustc can evaluate that constant, and VeriFast doesn't support the result.

unsafe fn consistent<T>(s: *mut S<T>)
//@ req (*s).v |-> _;
//@ ens false; //~should_fail
{
    unsafe { (*s).v = &mut []; }
}

// The result gives no access.
unsafe fn no_element<T>() -> *mut [T]
//@ req true;
//@ ens (result as *T)[..1] |-> _; //~should_fail
{
    &mut []
}

// Two of them can be the same address or not.
unsafe fn two_are_different<T>() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let a: *mut [T; 0] = &mut [];
    let b: *mut [T; 0] = &mut [];
    a != b
}

// Not the constant, but any reference to an empty array.
unsafe fn again_empty<'a>(r: &'a mut [u8; 0]) -> *mut [u8; 0]
//@ req true;
//@ ens true;
{
    let q = &mut *r; //~should_fail
    q as *mut [u8; 0]
}

unsafe fn again_one<'a>(r: &'a mut [u8; 1]) -> *mut [u8; 1]
//@ req true;
//@ ens true;
{
    let q = &mut *r; //~should_fail
    q as *mut [u8; 1]
}

// A length that isn't a literal could be anything.
unsafe fn again_n<'a, const N: usize>(r: &'a mut [u8; N]) -> *mut [u8; N]
//@ req true;
//@ ens true;
{
    let q = &mut *r; //~should_fail
    q as *mut [u8; N]
}

// Through a raw pointer: nothing says that it isn't null or misaligned.
unsafe fn from_raw(p: *mut [u32; 0]) -> *mut [u32; 0]
//@ req true;
//@ ens true;
{
    let q = unsafe { &mut *p }; //~should_fail
    q as *mut [u32; 0]
}

fn main() {}
