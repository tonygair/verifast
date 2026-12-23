// Ch16 (Fuse's `match self.iter { Some(ref mut iter) => .. }` on an `Option<I>`, I generic). The address of the payload
// `&(o as Some).0` of a generic Option<T> is std's `Option_Some_0_ptr::<T>(&o)`, at which open_points_to_Option_Some puts the
// payload's points-to (bin/rust/std/lib.rsspec). While the Option is open, a discriminant read of the place is answered Some
// if a fraction of the [f]Option_Some::<T>(&o) chunk AND a fraction of the typed payload chunk are held (for a T with a niche,
// the discriminant is the payload's bytes; see ch16_option_discr_niche.rs, _race.rs and _zero.rs).

#![allow(dead_code)]

pub struct Wrap<I> {
    iter: Option<I>,
}

unsafe fn touch<I>(it: *mut I) -> usize
//@ req *it |-> ?v0;
//@ ens *it |-> ?v1 &*& result == 7;
//@ on_unwind_ens false;
{
    7
}

// Fuse's shape: the payload is borrowed in place, then given to a callee that may change it.
unsafe fn get<I>(w: &mut Wrap<I>) -> usize
//@ req (*w).iter |-> std::option::Option::Some(?i0);
//@ ens std::option::Option_Some::<I>(&(*w).iter) &*& *std::option::Option_Some_0_ptr::<I>(&(*w).iter) |-> ?i1 &*& result == 7;
{
    //@ std::option::open_points_to_Option_Some(&(*w).iter);
    match w.iter {
        Some(ref mut iter) => unsafe { touch(iter) },
        None => unsafe { std::hint::unreachable_unchecked() },
    }
}

// The same, then the Option is closed again: it is still Some.
unsafe fn get_and_close<I>(w: &mut Wrap<I>) -> usize
//@ req (*w).iter |-> std::option::Option::Some(?i0);
//@ ens (*w).iter |-> std::option::Option::Some(?i1) &*& result == 7;
{
    //@ std::option::open_points_to_Option_Some(&(*w).iter);
    let r = match w.iter {
        Some(ref mut iter) => unsafe { touch(iter) },
        None => 0,
    };
    //@ std::option::close_points_to_Option_Some(&(*w).iter);
    r
}

// Under a fraction, the discriminant read while open is Some, and the value comes back unchanged.
unsafe fn peek<I>(o: *const Option<I>) -> bool
//@ req [?f](*o) |-> std::option::Option::Some(?i0);
//@ ens [f](*o) |-> std::option::Option::Some(i0) &*& result == true;
{
    //@ std::option::open_points_to_Option_Some(o);
    let r = match *o {
        Some(_) => true,
        None => false,
    };
    //@ std::option::close_points_to_Option_Some(o);
    r
}

// A Some that is not opened: the discriminant is read from the value, as before.
unsafe fn not_opened<I>(o: *const Option<I>) -> bool
//@ req [?f](*o) |-> std::option::Option::Some(?i0);
//@ ens [f](*o) |-> std::option::Option::Some(i0) &*& result == true;
{
    match *o {
        Some(_) => true,
        None => false,
    }
}

// Refused: the payload's chunk is not there unless the Option is opened.
unsafe fn without_open<I>(w: &mut Wrap<I>) -> usize
//@ req (*w).iter |-> std::option::Option::Some(?i0);
//@ ens true;
{
    match w.iter {
        Some(ref mut iter) => unsafe { touch(iter) }, //~should_fail
        None => 0,
    }
}

// Refused: a None cannot be opened (std's lemma asks for a Some).
unsafe fn open_none<I>(w: &mut Wrap<I>)
//@ req (*w).iter |-> std::option::Option::None;
//@ ens true;
{
    //@ std::option::open_points_to_Option_Some(&(*w).iter); //~should_fail
}

// Refused: while opened, the variant read is Some; the None arm is not reached, so a false claim there is not checked, but
// a false claim about the result of the Some arm is.
unsafe fn wrong_result<I>(w: &mut Wrap<I>) -> usize
//@ req (*w).iter |-> std::option::Option::Some(?i0);
//@ ens result == 0; //~should_fail
{
    //@ std::option::open_points_to_Option_Some(&(*w).iter);
    let r = match w.iter {
        Some(ref mut iter) => unsafe { touch(iter) },
        None => 0,
    };
    //@ std::option::close_points_to_Option_Some(&(*w).iter);
    r
}

// Refused: after the close, the payload's chunk is gone.
unsafe fn use_after_close<I>(w: &mut Wrap<I>) -> usize
//@ req (*w).iter |-> std::option::Option::Some(?i0);
//@ ens true;
{
    //@ std::option::open_points_to_Option_Some(&(*w).iter);
    //@ std::option::close_points_to_Option_Some(&(*w).iter);
    match w.iter {
        Some(ref mut iter) => unsafe { touch(iter) }, //~should_fail
        None => 0,
    }
}

// Refused (G418's shape): an Option_Some chunk for another payload type at the same address does not answer the read.
unsafe fn other_type(o: *mut Option<u16>) -> bool
//@ req (*(o as *std::option::Option<u8>)) |-> std::option::Option::Some(?x);
//@ ens true;
{
    //@ std::option::open_points_to_Option_Some(o as *std::option::Option<u8>);
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

fn main() {}
