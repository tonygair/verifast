// Ch16 (the fix of the attack on 7587a9b8): a discriminant read of an Option<T> place is answered Some from std's
// Option_Some::<T> chunk only if a typed payload chunk `*Option_Some_0_ptr::<T>(o) |-> _` is held too. For a T with a niche,
// Option<T> has no tag: its discriminant is the payload's own bytes, so Option_Some alone says nothing about them.
// Each niche type below is checked both ways: with the payload chunk the read is Some; without it the read is refused.
// The rule is the same for every T (no layout is modelled), so a type without a niche (u8) and a type parameter are
// checked the same way.

#![allow(dead_code)]

use std::ptr::NonNull;
use std::num::NonZero;

// ---- Positive controls ----

// A type parameter, with different fractions of the two chunks.
unsafe fn generic_fractions<T>(o: *const Option<T>) -> bool
//@ req [1/4]std::option::Option_Some::<T>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<T>(o) |-> ?v);
//@ ens [1/4]std::option::Option_Some::<T>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<T>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

// Dummy fractions of both.
unsafe fn generic_dummy<T>(o: *const Option<T>) -> bool
//@ req [_]std::option::Option_Some::<T>(o) &*& [_](*std::option::Option_Some_0_ptr::<T>(o) |-> ?v);
//@ ens result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn nonnull_with_payload(o: *const Option<NonNull<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn ref_with_payload<'a>(o: *const Option<&'a u8>) -> bool
//@ req [1/2]std::option::Option_Some::<&'a u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<&'a u8>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<&'a u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<&'a u8>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn mut_ref_with_payload<'a>(o: *const Option<&'a mut u8>) -> bool
//@ req [1/2]std::option::Option_Some::<&'a mut u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<&'a mut u8>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<&'a mut u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<&'a mut u8>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn box_with_payload(o: *const Option<Box<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::boxed::Box<u8, std::alloc::Global>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::boxed::Box<u8, std::alloc::Global>>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<std::boxed::Box<u8, std::alloc::Global>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::boxed::Box<u8, std::alloc::Global>>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn nonzero_with_payload(o: *const Option<NonZero<usize>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::num::NonZero<usize>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::num::NonZero<usize>>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<std::num::NonZero<usize>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::num::NonZero<usize>>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn bool_with_payload(o: *const Option<bool>) -> bool
//@ req [1/2]std::option::Option_Some::<bool>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<bool>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<bool>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<bool>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn char_with_payload(o: *const Option<char>) -> bool
//@ req [1/2]std::option::Option_Some::<char>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<char>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<char>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<char>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn option_with_payload(o: *const Option<Option<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::option::Option<u8>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::option::Option<u8>>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<std::option::Option<u8>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::option::Option<u8>>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

unsafe fn u8_with_payload(o: *const Option<u8>) -> bool
//@ req [1/2]std::option::Option_Some::<u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<u8>(o) |-> ?v);
//@ ens [1/2]std::option::Option_Some::<u8>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<u8>(o) |-> v) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

// ---- Refused: Option_Some without the payload chunk (the attack's O1 shape), one per type ----

unsafe fn generic_some_only<T>(o: *const Option<T>) -> bool
//@ req [1/2]std::option::Option_Some::<T>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn nonnull_some_only(o: *const Option<NonNull<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn ref_some_only<'a>(o: *const Option<&'a u8>) -> bool
//@ req [1/2]std::option::Option_Some::<&'a u8>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn mut_ref_some_only<'a>(o: *const Option<&'a mut u8>) -> bool
//@ req [1/2]std::option::Option_Some::<&'a mut u8>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn box_some_only(o: *const Option<Box<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::boxed::Box<u8, std::alloc::Global>>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn nonzero_some_only(o: *const Option<NonZero<usize>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::num::NonZero<usize>>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn bool_some_only(o: *const Option<bool>) -> bool
//@ req [1/2]std::option::Option_Some::<bool>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn char_some_only(o: *const Option<char>) -> bool
//@ req [1/2]std::option::Option_Some::<char>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn option_some_only(o: *const Option<Option<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::option::Option<u8>>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

unsafe fn u8_some_only(o: *const Option<u8>) -> bool
//@ req [1/2]std::option::Option_Some::<u8>(o);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

// ---- Refused: a payload chunk that is not the typed payload of this Option ----

// A typed chunk of another type at the payload's address.
unsafe fn payload_other_type(o: *const Option<NonNull<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& [1/2](*(std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o) as *usize) |-> ?v);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

// The payload of another Option.
unsafe fn payload_other_option(o: *const Option<NonNull<u8>>, o2: *const Option<NonNull<u8>>) -> bool
//@ req [1/2]std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<std::ptr::NonNull<u8>>(o2) |-> ?v);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

// A maybe-uninitialized payload chunk (points_to_), as after the payload was moved out.
unsafe fn payload_uninit<T>(o: *const Option<T>) -> bool
//@ req [1/2]std::option::Option_Some::<T>(o) &*& [1/2](*std::option::Option_Some_0_ptr::<T>(o) |-?-> _);
//@ ens true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

fn main() {}
