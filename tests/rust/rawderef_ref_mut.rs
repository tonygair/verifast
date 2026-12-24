// rawderef-ref (2026-12-24). Without -track_raw_ref_mut, `&mut E`, where E is reached through a raw pointer, used to be only the address of E, so a
// `&mut` to a null, dangling or freed place verified, also in a safe function. Making such a reference is undefined behavior, also if it is never used.
// Now it asks for a fraction of E's memory (check_ref_mut_raw, check_slice_ref_mut_raw in aliasing.rsspec) and gives it back.
// Run with -allow_should_fail -allow_dead_code (default flags otherwise).

use std::ptr::{slice_from_raw_parts_mut, NonNull};

struct Pair { a: u8, b: u8 }

// ---- Accepted

unsafe fn ok_write(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 2;
{
    let r = &mut *p;
    *r = 2;
}

unsafe fn ok_uninit(p: *mut u8)
//@ req *p |-> _;
//@ ens *p |-> 5;
{
    let r = &mut *p;
    *r = 5;
}

unsafe fn ok_fraction(p: *mut u8) -> u8
//@ req [1/2](*p |-> ?v);
//@ ens [1/2](*p |-> v) &*& result == v;
{
    let r = &mut *p;
    *r
}

unsafe fn ok_field(p: *mut Pair)
//@ req (*p).a |-> ?a &*& (*p).b |-> ?b;
//@ ens (*p).a |-> 7 &*& (*p).b |-> b;
{
    let r = &mut (*p).a;
    *r = 7;
}

unsafe fn ok_nonnull(p: *mut u8) -> NonNull<u8>
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result.as_ptr() == p;
{
    NonNull::new_unchecked(&mut *p)
}

unsafe fn ok_generic<T>(p: *mut T) -> *mut T
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == p;
{
    &mut *p as *mut T
}

// A place of a generic `T: ?Sized`, with its memory (the Rc::get_mut_unchecked shape).
unsafe fn ok_unsized_generic<T: ?Sized>(p: *mut T) -> *mut T
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == p;
{
    &mut *p as *mut T
}

unsafe fn ok_slice(x: *mut u8)
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens x[..2] |-> vs;
{
    let s: &mut [u8] = &mut *slice_from_raw_parts_mut(x, 2);
    let _q = s as *mut [u8];
}

// ---- Refused

// The shapes of the report: a safe function, a null, a dangling and a freed pointer.
fn bad_null() {
    let p = 0 as *mut i32;
    let _r: &mut i32 = unsafe { &mut *p }; //~should_fail
}

fn bad_dangling() {
    let p = 4 as *mut i32;
    let _r: &mut i32 = unsafe { &mut *p }; //~should_fail
}

fn bad_freed() {
    unsafe {
        let layout = std::alloc::Layout::new::<u8>();
        let p = std::alloc::alloc(layout);
        if p.is_null() { std::alloc::handle_alloc_error(layout); }
        std::alloc::dealloc(p, layout);
        let _r: &mut u8 = &mut *p; //~should_fail
    }
}

// The Ch29 mutant: BoxRaw::new_unchecked with `&mut *ptr`, where ptr is only known to be non-null.
unsafe fn bad_nonnull(ptr: *mut i32) -> NonNull<i32>
//@ req ptr as usize != 0;
//@ ens result.as_ptr() == ptr;
{
    NonNull::new_unchecked(&mut *ptr) //~should_fail
}

unsafe fn bad_field(p: *mut Pair)
//@ req (*p).b |-> ?b &*& pointer_within_limits(&(*p).a) == true;
//@ ens (*p).b |-> b;
{
    let _r = &mut (*p).a; //~should_fail
}

unsafe fn bad_generic<T>(p: *mut T) -> *mut T
//@ req true;
//@ ens result == p;
{
    &mut *p as *mut T //~should_fail
}

unsafe fn bad_unsized_generic<T: ?Sized>(p: *mut T) -> *mut T
//@ req true;
//@ ens result == p;
{
    &mut *p as *mut T //~should_fail
}

unsafe fn bad_slice(x: *mut u8)
//@ req x[..1] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true;
//@ ens x[..1] |-> vs;
{
    let _s: &mut [u8] = &mut *slice_from_raw_parts_mut(x, 2); //~should_fail
}

unsafe fn bad_slice_null()
//@ req true;
//@ ens true;
{
    let _s: &mut [u8] = &mut *slice_from_raw_parts_mut(0 as *mut u8, 0); //~should_fail
}

unsafe fn ok_str(s: *mut str)
//@ req (s as *u8)[..s.len()] |-> ?bs &*& (0 < s.len() || s as *u8 as usize != 0);
//@ ens (s as *u8)[..s.len()] |-> bs;
{
    let _r: &mut str = &mut *s;
}

unsafe fn bad_str(s: *mut str)
//@ req true;
//@ ens true;
{
    let _r: &mut str = &mut *s; //~should_fail
}

fn main() {}
