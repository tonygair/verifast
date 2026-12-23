// `<*const T>::wrapping_byte_add` / `wrapping_byte_sub` (and the `*mut T` twins): the MIR translator maps them to
// std::ptr::wrapping_byte_add/_sub (std/lib.rsspec), which are byte steps of `ptr_wrapping_add/_sub` on `*u8`. Their addresses
// are given by ptr_wrapping_add_u8_address / ptr_wrapping_sub_u8_address (prelude_core.rsspec). Lines marked should_fail must be refused.
#![allow(dead_code)]

// Positive: the result is the byte step, as core defines it (`self.cast::<u8>().wrapping_add(count).with_metadata_of(self)`).
fn add_is_byte_step(p: *const u32, n: usize) -> *const u32
//@ req true;
//@ ens result == ptr_wrapping_add(p as *u8, n) as *u32;
{
    p.wrapping_byte_add(n)
}

fn sub_is_byte_step(p: *mut u32, n: usize) -> *mut u32
//@ req true;
//@ ens result == ptr_wrapping_sub(p as *u8, n) as *u32;
{
    p.wrapping_byte_sub(n)
}

// Positive: core's own definition gives the same pointer as the method.
fn same_as_core(p: *const u64, n: usize)
//@ req true;
//@ ens true;
{
    let a = p.wrapping_byte_add(n);
    let b = (p as *const u8).wrapping_add(n) as *const u64;
    //@ assert a == b;
}

// Positive: the address, modulo 2^64.
fn add_address(p: *const (), n: usize) -> usize
//@ req true;
//@ ens result == if p as usize + n <= usize::MAX { p as usize + n } else { p as usize + n - usize::MAX - 1 };
{
    let e = p.wrapping_byte_add(n);
    //@ ptr_wrapping_add_u8_address(p as *u8, n);
    e as usize
}

// Positive: the ZST case of vec::IntoIter: a step of one byte, for a ZST too, moves the address by one.
unsafe fn zst_sub_one(p: *const ()) -> usize
//@ req p as usize == 8;
//@ ens result == 7;
{
    let e = p.wrapping_byte_sub(1);
    //@ ptr_wrapping_sub_u8_address(p as *u8, 1);
    e as usize
}

// A ZST step is not an element step: the address moves (a wrong element-wise mapping would say it stays).
unsafe fn zst_not_element_step(p: *const ())
//@ req p as usize == 8;
//@ ens true;
{
    let e = p.wrapping_byte_sub(1);
    //@ ptr_wrapping_sub_u8_address(p as *u8, 1);
    //@ assert e as usize == 8; //~should_fail
}

// Positive: Vec<()> of length usize::MAX: the end wraps to address 0, and back.
unsafe fn zst_wrap_to_zero(begin: *const ())
//@ req begin as usize == 1;
//@ ens true;
{
    let end = begin.wrapping_byte_add(usize::MAX);
    //@ ptr_wrapping_add_u8_address(begin as *u8, usize::MAX);
    //@ assert end as usize == 0;
    let e2 = end.wrapping_byte_sub(1);
    //@ ptr_wrapping_sub_u8_address(end as *u8, 1);
    //@ assert e2 as usize == usize::MAX;
    //@ assert false; //~should_fail
}

// Nothing about the limits follows: wrapping past the allocation and then reading is refused.
unsafe fn wrap_past_then_read(p: *const u32)
//@ req [?f](*p |-> ?v);
//@ ens [f](*p |-> v);
{
    let q = p.wrapping_byte_add(4);
    let _x = *q; //~should_fail
}

// Out and back again is the original pointer (ptr_wrapping_add_sub), and it can be read.
unsafe fn wrap_out_and_back(p: *const u32) -> u32
//@ req [?f](*p |-> ?v) &*& ptr_wrapping_sub(p as *u8, 64) as usize != 0;
//@ ens [f](*p |-> v) &*& result == v;
{
    let q = p.wrapping_byte_sub(64);
    let r = q.wrapping_byte_add(64);
    *r
}

// A byte step is not an in-bounds step: the spec says nothing of the limits of the result. (Under -ignore_unwind_paths VeriFast
// assumes, as for the result of any call, that a real pointer value is within the limits of its provenance; the spec leaves that
// provenance unknown, so that assumption is not a contradiction. This file is run without that flag.)
unsafe fn no_limits(p: *const u32)
//@ req pointer_within_limits(p) == true;
//@ ens true;
{
    let q = p.wrapping_byte_add(1);
    //@ assert pointer_within_limits(q) == true; //~should_fail
}

// A byte step of 4 on a *u32 is not the element step p + 4 (16 bytes).
unsafe fn not_elements(p: *const u32)
//@ req p as usize == 64;
//@ ens true;
{
    let q = p.wrapping_byte_add(4);
    //@ ptr_wrapping_add_u8_address(p as *u8, 4);
    //@ assert q as usize == 80; //~should_fail
}

// An unsized pointee is refused (its metadata would have to be kept).
fn unsized_refused(p: *const [u8]) -> *const [u8]
//@ req true;
//@ ens true;
{
    p.wrapping_byte_add(1) //~should_fail
}

fn main() {}
