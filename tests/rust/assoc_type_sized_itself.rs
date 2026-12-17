// SOUNDNESS (G409): whether an associated type is Sized follows from a bound on the type itself, not from one on another type in its bounds.
// With a Sized A, a pointer to A has no metadata, so two slices of different lengths would have the same length.

pub trait Tr2 { type B: ?Sized; }
impl Tr2 for [u8] { type B = u8; }

pub trait Nested { type A: ?Sized + Tr2<B: Sized>; }
pub trait Implicit { type A: ?Sized + Tr2<B: Copy>; }
pub trait Unsized { type A: ?Sized + Tr2; }
pub struct X;
impl Nested for X { type A = [u8]; }
impl Implicit for X { type A = [u8]; }
impl Unsized for X { type A = [u8]; }

fn nested<T: Nested>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

fn implicit<T: Implicit>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

fn unsized_<T: Unsized>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none; //~should_fail
{
}

// Twins: A is Sized.
pub trait Plain { type A; }
pub trait Bounded { type A: Tr2<B: Copy>; }
pub trait Args<'b, U> { type A: Tr2; }

fn plain<T: Plain>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none;
{
}

fn bounded<T: Bounded>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none;
{
}

fn args<'b, T: Args<'b, u8>>(p: *const T::A)
//@ req true;
//@ ens (p as pointer).metadata == pointer_metadata_none;
{
}

fn main() {}
