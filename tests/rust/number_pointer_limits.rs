// SOUNDNESS (G193). Arithmetic on a null pointer, or on a pointer made from a number, is undefined behavior, unless the offset is 0 bytes. VeriFast took the limits of
// such a pointer to be all addresses.
#![allow(dead_code)]

#[repr(C)]
pub struct S { a: u64, b: u64 }

// Safe fns

pub fn number_add() {
    let p = 16 as *const u8;
    let _q = unsafe { p.add(1) }; //~should_fail
}

pub fn null_add(p: *const u8) {
    if p as usize == 0 {
        //@ ptr_provenance_min_addr_zero((p as pointer).provenance);
        let _q = unsafe { p.add(1) }; //~should_fail
    }
}

// VeriFast took q to be null, so it did not look at the write. An optimizer can take q not to be null.
pub fn number_sub(a: usize) {
    if 0 < a && a < 1000 {
        let p = a as *const u8;
        let q = unsafe { p.sub(a) }; //~should_fail
        if q != 0 as *const u8 {
            unsafe { *(8 as *mut u8) = 1; }
        }
    }
}

pub fn null_field() {
    let p = 0 as *const S;
    //@ produce_limits(p);
    let _q = unsafe { &raw const (*p).b }; //~should_fail
}

pub fn null_element(p: *const [u8; 2]) {
    if p as usize == 0 {
        //@ ptr_provenance_min_addr_zero((p as pointer).provenance);
        let _q = unsafe { &raw const (*p)[1] }; //~should_fail
    }
}

// The address is that of a real place, but the new pointer is not a pointer into it.
pub fn same_address(p: *const u8) {
    let q = (p as usize) as *const u8;
    let _r = unsafe { q.add(1) }; //~should_fail
}

pub fn offset_from() {
    let p = 16 as *const u8;
    let q = 24 as *const u8;
    let _d = unsafe { q.offset_from(p) }; //~should_fail
}

// Ghost code: the limits of a number outside the range of usize are not known.
/*@
lem out_of_range()
    req true;
    ens false;
{
    number_provenance_limits(-1); //~should_fail
}
@*/

// Correct uses

pub fn add_zero(a: usize) -> bool
//@ req true;
//@ ens result == true;
{
    let p = a as *const u8;
    let q = unsafe { p.add(0) };
    q as usize == a
}

pub fn zero_sized(a: usize) -> usize
//@ req true;
//@ ens result == a;
{
    let p = a as *const ();
    let q = unsafe { p.add(5) };
    q as usize
}

unsafe fn zero_is_null(a: usize) -> *const u8
//@ req a == 0;
//@ ens result == 0;
{
    a as *const u8
}

fn main() {}
