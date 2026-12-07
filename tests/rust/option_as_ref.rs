// verifast_options{ignore_unwind_paths}

// The spec of Option::as_ref.

#![allow(invalid_reference_casting)]

use std::cell::Cell;

//@ use std::option::{Option, Option_Some, Option_Some_0_ptr, Option_as_ref_token, Option_as_ref_end, open_points_to_Option_Some, close_points_to_Option_Some};

/*@

// The lemma Option_as_ref_end has no proof in lib.rsspec. This is it.
lem option_as_ref_end_proof<T>(o: *Option<T>)
    req Option_as_ref_token::<T>(o, ?r, ?f, ?v) &*& [f/2](*r |-> v) &*& ref_initialized(r);
    ens [f](*o |-> Option::Some(v));
{
    open Option_as_ref_token(o, r, f, v);
    end_ref_readonly(r);
    close_points_to_Option_Some(o);
}
@*/

// The contract of as_ref, proved for a fn that does the same. VeriFast can't take the address of the value inside a generic enum
// (`Some(ref x)`), so that address comes in as `q`, and is_some stands for the match.
unsafe fn as_ref_given_address<'a, T>(s: &'a Option<T>, q: *const T) -> Option<&'a T>
//@ req [?f](*s |-> ?o) &*& q == Option_Some_0_ptr(s);
/*@
ens match o {
        Option::None => [f](*s |-> o) &*& result == Option::None,
        Option::Some(v) => result == Option::Some(?r) &*& [f/2](*r |-> v) &*& ref_initialized(r) &*& Option_as_ref_token::<T>(s, r, f, v)
    };
@*/
{
    let p = s as *const Option<T>;
    //@ let s1 = precreate_ref(p);
    //@ init_ref_readonly(s1, 1/2);
    let b = (&*p).is_some();
    //@ end_ref_readonly(s1);
    if b {
        //@ assert o == Option::Some(?v);
        //@ open_points_to_Option_Some(s);
        //@ let r = precreate_ref(q);
        //@ init_ref_readonly(r, 1/2);
        let x = &*q;
        //@ close Option_as_ref_token::<T>(s, r, f, v);
        Some(&*x)
    } else {
        //@ match o { Option::None => {} Option::Some(v) => {} }
        None
    }
}

unsafe fn read(o: &Option<u32>) -> u32
//@ req [?f](*o |-> ?v) &*& [?g]ref_initialized(o);
//@ ens [f](*o |-> v) &*& [g]ref_initialized(o) &*& match v { Option::None => result == 0, Option::Some(n) => result == n };
{
    match (*o).as_ref() {
        None => 0,
        Some(x) => {
            let n = *x;
            //@ Option_as_ref_end(o);
            n
        }
    }
}

// While there is a reference to the value, the permission for the Option is not there.
unsafe fn not_ended(o: &Option<u32>) -> u32
//@ req [?f](*o |-> ?v) &*& [?g]ref_initialized(o);
//@ ens [f](*o |-> v) &*& [g]ref_initialized(o); //~should_fail
{
    match (*o).as_ref() {
        None => 0,
        Some(x) => *x,
    }
}

// The reference can't be used after its end.
unsafe fn read_after_end(o: &Option<u32>) -> u32
//@ req *o |-> ?v &*& [?g]ref_initialized(o);
//@ ens *o |-> v &*& [g]ref_initialized(o);
{
    match (*o).as_ref() {
        None => 0,
        Some(x) => {
            //@ Option_as_ref_end(o);
            *x //~should_fail
        }
    }
}

// An immutable variable: VeriFast does not track the reference to it.
unsafe fn of_variable(p: *const Option<u32>) -> u32
//@ req [?f](*p |-> ?v);
//@ ens [f](*p |-> v) &*& match v { Option::None => result == 0, Option::Some(n) => result == n };
{
    let o = *p;
    match o.as_ref() {
        None => 0,
        Some(x) => {
            let n = *x;
            //@ Option_as_ref_end(&o);
            n
        }
    }
}

// The variable's permission must be there again at the end.
unsafe fn of_variable_not_ended(p: *const Option<u32>) -> u32
//@ req [?f](*p |-> ?v);
//@ ens [f](*p |-> v);
{
    let o = *p;
    match o.as_ref() {
        None => 0,
        Some(x) => *x,
    }
} //~should_fail

// The result can't be used to write, also if the caller has the full permission for the Option.
unsafe fn write(o: &Option<u32>)
//@ req *o |-> ?v &*& ref_initialized(o);
//@ ens true;
{
    match (*o).as_ref() {
        None => {}
        Some(x) => {
            let p = x as *const u32 as *mut u32;
            *p = 1; //~should_fail
        }
    }
}

// The address of the value is not the address of the Option.
unsafe fn same_address(o: &Option<u32>) -> *const u32
//@ req *o |-> ?v &*& ref_initialized(o) &*& v != Option::None;
//@ ens result == o as *u32; //~should_fail
{
    match (*o).as_ref() {
        None => std::ptr::null(),
        Some(x) => x as *const u32,
    }
}

unsafe fn no_permission(o: &Option<u32>)
//@ req ref_initialized(o);
//@ ens true;
{
    (*o).as_ref(); //~should_fail
}

unsafe fn not_a_reference(o: *const Option<u32>)
//@ req *o |-> ?v;
//@ ens true;
{
    (&*o).as_ref(); //~should_fail
}

unsafe fn always_some(o: &Option<u32>)
//@ req *o |-> ?v &*& ref_initialized(o);
//@ ens ref_initialized(o) &*& v != Option::None; //~should_fail
{
    (*o).as_ref();
    /*@
    match v {
        Option::None => { leak *o |-> _; }
        Option::Some(v0) => { leak Option_as_ref_token::<u32>(o, ?r, _, _) &*& [_](*r |-> _) &*& ref_initialized(r); }
    }
    @*/
}

// A limit: nothing can be written to a cell inside the Option.
unsafe fn cell(o: &Option<Cell<u32>>)
//@ req *o |-> ?v &*& ref_initialized(o);
//@ ens true;
{
    match (*o).as_ref() {
        None => {}
        Some(x) => {
            let p = x as *const Cell<u32> as *mut u32; // what Cell::as_ptr does
            *p = 1; //~should_fail
        }
    }
}

fn main() {}
