#![feature(array_repeat)]

// A function item passed as a value for a generic parameter is accepted only if it is a safe, Rust-ABI fn of std (not
// an intrinsic) whose signature and generic arguments mention no lifetime, and whose generic arguments are built only
// from std types (no type of this crate, no type parameter, no closure, no fn item). Such a value is zero-sized and
// well typed, and calling it runs std code that can only take and return values of its signature's types: it cannot
// keep a borrow, and it reaches no impl of this crate. Every other fn item is still refused, as a closure whose body
// is not verified is (fn_item_operand.rs).

unsafe fn take<F>(f: F) -> F
//@ req true;
//@ ens result == f;
{
    f
}

fn take_owned<F>(f: F) -> F
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <F>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    f
}

// Accepted: safe std fns without lifetimes.

fn pass_from_le_bytes() {
    let _f = unsafe { take(u16::from_le_bytes) };
}

fn pass_from_be_bytes() {
    let _f = unsafe { take(u16::from_be_bytes) };
}

fn pass_wrapping_add() {
    let _f = unsafe { take(u8::wrapping_add) };
}

fn pass_generic_std_args() {
    let _f = unsafe { take(std::mem::drop::<Option<u8>>) };
}

// A safe fn's contract asks for ownership: a fn item's ownership is trivial (it is zero-sized and well typed).
fn pass_owned()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g = u16::from_le_bytes;
    //@ close_fn_item_own(t, g);
    let f = take_owned(g);
    //@ open_fn_item_own(t, f);
}

// Without close_fn_item_own, there is no ownership to give.
fn fail_owned_unclosed()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let _f = take_owned(u16::from_le_bytes); //~should_fail
}

// close_fn_item_own is only for fn items: not for another type.
fn fail_close_own_other(x: u8)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_fn_item_own(t, x); //~should_fail
}

// Nor for a closure (whose ownership comes from close_closure_own, for a verified one).
fn fail_close_own_closure()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let c = |x: u8| x;
    //@ close_fn_item_own(t, c); //~should_fail
}

// Refused: a fn of this crate, even a safe one (with -skip_specless_fns its body need not be verified).

fn local_half(x: u8) -> u8 {
    x / 2
}

fn fail_local() {
    let _f = unsafe { take(local_half) }; //~should_fail
}

// Refused: an unsafe std fn.

fn fail_unsafe() {
    let _f = unsafe { take(std::ptr::read::<u8>) }; //~should_fail
}

// Refused: a signature with a lifetime (late-bound).

fn fail_lifetime_late() {
    let _f = unsafe { take(<[u8]>::len) }; //~should_fail
}

// Refused: a signature with a lifetime (`'static` only).

fn fail_lifetime_static() {
    let _f = unsafe { take(std::string::String::leak::<'static>) }; //~should_fail
}

// Refused: a generic argument that is a type of this crate (its impls are not verified with -skip_specless_fns).

struct Local;

fn fail_local_type_arg() {
    let _f = unsafe { take(std::mem::drop::<Local>) }; //~should_fail
}

// Refused: a generic argument that is a type parameter.

fn fail_param_type_arg<T>() {
    let _f = unsafe { take(std::mem::drop::<T>) }; //~should_fail
}

// Refused: a generic argument that is a fn pointer type.

fn fail_fn_ptr_type_arg() {
    let _f = unsafe { take(std::mem::drop::<fn(u8)>) }; //~should_fail
}

// Accepted: a const generic argument that is a known value.

fn pass_const_value() {
    let _f = unsafe { take(std::convert::identity::<[u8; 4]>) };
}

// Refused: a const parameter, in an array length or as a const argument. The fn item's type name (and so its typeid)
// would be the same for every N, while the type is not.

fn fail_const_param_array<const N: usize>() {
    let _f = unsafe { take(std::convert::identity::<[u8; N]>) }; //~should_fail
}

fn fail_const_param_arg<const N: usize>() {
    let _f = unsafe { take(std::array::repeat::<u8, N>) }; //~should_fail
}

fn main() {}
