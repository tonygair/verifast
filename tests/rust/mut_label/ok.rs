// The label `~mut` gives a proof the permission for an immutable variable (or part of one). A raw borrow of such a variable is refused (G316, see the
// other files here), unless all of the variable is in an UnsafeCell.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct P { a: u8, b: u8 }

// Rust allows changing all of the variable.
unsafe fn cell() -> u8
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ d = UnsafeCell::new(7u8);
    let p = &raw const d as *mut u8;
    p.write(8);
    p.read()
}

unsafe fn cells() -> u8
//@ req true;
//@ ens true;
{
    let /*@~mut@*/ d = [UnsafeCell::new(7u8), UnsafeCell::new(7u8)];
    let _p = &raw const d[1] as *mut u8;
    0
}

// The variable is mutable for Rust too.
unsafe fn really_mut() -> i32
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ mut d: i32 = 7;
    d = d + 0;
    let p = &raw const d as *mut i32;
    *p = 8;
    d
}

// What is borrowed is not in the variable.
unsafe fn through_pointer(/*@~mut@*/ q: *mut P)
//@ req (*q).a |-> _;
//@ ens (*q).a |-> 8;
{
    let p = &raw const (*q).a as *mut u8;
    *p = 8;
}

unsafe fn read(/*@~mut@*/ d: P) -> u8
//@ req true;
//@ ens result == d.b;
{
    d.b
}

// A shared reference is a new pointer, without the permission to write.
unsafe fn through_ref() -> i32
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ d: i32 = 7;
    //@ let r0 = precreate_ref(&d);
    //@ ref_init_perm_inv::<i32>();
    //@ init_ref_readonly(r0, 1/2);
    let ref r = d;
    //@ end_ref_readonly(r0);
    let p = r as *const i32 as *mut i32;
    p.write(8); //~should_fail
    d
}

unsafe fn through_slice() -> u8
//@ req true;
//@ ens true;
{
    let /*@~mut@*/ d: [u8; 2] = [7, 7];
    //@ close_points_to(&d);
    //@ let r0 = precreate_ref(&d);
    //@ ref_init_perm_inv::<[u8; 2]>();
    //@ init_ref_readonly(r0, 1/2);
    let s: &[u8] = &d;
    let p = s.as_ptr() as *mut u8; // `s.as_ptr()` reborrows s, so before r0 is ended.
    //@ end_ref_readonly(r0);
    //@ open_points_to(&d);
    p.write(8); //~should_fail
    0
}

fn main() {}
