// Bounds that do and do not put `is_Freeze(typeid(T))` in a safe fn's generated contract (see freeze_bound.rs). These fns
// have no explicit spec, so each body is verified against the generated contract, and the assert tests what it gives.

#![feature(freeze)]
#![feature(specialization)]
#![allow(dead_code)]
#![allow(incomplete_features)]

use std::marker::Freeze;

fn direct_bound<T: Freeze>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true;
}

trait Marker {}
impl<T: Freeze> Marker for T {}

fn marker_bound<T: Marker>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true;
}

fn no_bound<T>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// The bound is on another type parameter.
fn other_param<T, U: Marker>(_x: *mut T, _y: *mut U) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// Named like core's marker, but its impl has no Freeze bound: UnsafeCell<u8> implements it.
trait FreezeMarker {}
impl<T> FreezeMarker for T {}

fn name_only<T: FreezeMarker>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// A trait of this crate named Freeze. (With the path core::marker::Freeze, the crate is refused: see std_lookalike.rs.)
mod marker {
    pub(crate) trait Freeze {}
    impl<T> Freeze for T {}
}

fn path_only<T: marker::Freeze>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// More than one impl.
trait TwoImpls {}
impl<T: Freeze> TwoImpls for T {}
impl TwoImpls for u8 {}

fn two_impls<T: TwoImpls>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// Not crate-private.
pub trait Public {}
impl<T: Freeze> Public for T {}

fn public_trait<T: Public>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// Public, in a private module, and re-exported.
mod private {
    pub trait Reexported {}
    impl<T: super::Freeze> Reexported for T {}
}
pub use private::Reexported;

fn reexported_trait<T: Reexported>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// The only impl is not for the bounded type itself: Cell<u8> implements it.
trait NotBlanket {}
impl<T: Freeze> NotBlanket for std::cell::Cell<T> {}

fn not_blanket<T: NotBlanket>(_x: *mut T) {
    //@ assert is_Freeze(typeid(T)) == true; //~should_fail
}

// The impl's bound does not count in the fns of a trait impl that verified code can call through the trait: here,
// `required` has the generated contract, and `default` has that of its default body.
trait Op {
    fn required(x: *mut Self);
    fn default(_x: *mut Self) {}
}

impl<T: Marker> Op for T {
    fn required(_x: *mut T) {
        //@ assert is_Freeze(typeid(T)) == true; //~should_fail
    }
    fn default(_x: *mut T) {
        //@ assert is_Freeze(typeid(T)) == true; //~should_fail
    }
}

// Nor in those of a trait of another crate, which can have a contract in a spec file.
pub struct P { p: *mut u8 }

impl<T: Marker> PartialEq<*mut T> for P {
    fn eq(&self, _other: &*mut T) -> bool {
        //@ assert is_Freeze(typeid(T)) == true; //~should_fail
        true
    }
}

fn main() {}
