// VeriFast does not tell some Rust types apart. If that makes the headers of two impls the same, `<T as Trait>::A` would stand
// for the associated types of both, so nothing is known of it (G190).

use std::cell::UnsafeCell;
use std::mem::ManuallyDrop;

pub struct W<T> { p: *const T }
pub enum E { X, Y }

pub trait Cell { type A; }
impl Cell for W<u8> { type A = u8; }
impl Cell for W<UnsafeCell<u8>> { type A = u16; }
impl Cell for W<u32> { type A = u32; }

pub trait Drp { type A; }
impl Drp for W<ManuallyDrop<u8>> { type A = u8; }
impl Drp for W<u8> { type A = u16; }

pub trait Raw { type A; }
impl Raw for *const u8 { type A = u8; }
impl Raw for *mut u8 { type A = u16; }
impl Raw for *mut u16 { type A = u16; }

pub trait Gen { type A; }
impl<T> Gen for W<*const T> { type A = u8; }
impl<T> Gen for W<*mut T> { type A = u16; }
impl<T> Gen for W<&'static T> { type A = u32; }

// The other impl applies to W<UnsafeCell<u8>>, which VeriFast did not tell apart from W<u8> before G266 stage 3. Its header is generic,
// so it still counts as one that may apply to W<u8>.
pub trait Mark {}
impl Mark for W<UnsafeCell<u8>> {}
pub trait Blanket { type A; }
impl Blanket for W<u8> { type A = u8; }
impl Blanket for char { type A = u32; }
impl<T: Mark> Blanket for T { type A = u16; }

// VeriFast's projection types do not include the trait's const args.
pub trait Num<const N: usize> { type A; }
impl Num<1> for u8 { type A = u8; }
impl Num<2> for u8 { type A = u16; }

// A closure is like `()`.
pub trait Clo { type A; }
impl Clo for () { type A = u8; }
impl Clo for char { type A = u32; }
impl Clo for E { type A = u16; }
impl<F: FnMut(char) -> bool> Clo for F { type A = u16; }

/*@

// UnsafeCell<u8> is a type of its own (G266 stages 3 and 4), so the impls for W<u8> and W<UnsafeCell<u8>> no longer clash: A of W<u8> is u8.
lem cell1() req true; ens typeid(<W<u8> as Cell>::A) == typeid(u8);
{}
lem cell2() req true; ens typeid(<W<u8> as Cell>::A) == typeid(u16); //~should_fail
{}
lem cell3() req true; ens typeid(<W<u32> as Cell>::A) == typeid(u32);
{}

// ManuallyDrop<u8> is a type of its own too (G266 stage 5): A of W<u8> is u16, as in Rust.
lem drp1() req true; ens typeid(<W<u8> as Drp>::A) == typeid(u8); //~should_fail
{}
lem drp2() req true; ens typeid(<W<u8> as Drp>::A) == typeid(u16);
{}

lem raw1() req true; ens typeid(<*u8 as Raw>::A) == typeid(u8); //~should_fail
{}
lem raw2() req true; ens typeid(<*u8 as Raw>::A) == typeid(u16); //~should_fail
{}
lem raw3() req true; ens typeid(<*u16 as Raw>::A) == typeid(u16);
{}

lem gen1<T>() req true; ens typeid(<W<*T> as Gen>::A) == typeid(u8); //~should_fail
{}
lem gen2<T>() req true; ens typeid(<W<*T> as Gen>::A) == typeid(u16); //~should_fail
{}
lem gen3<T>() req true; ens typeid(<W<&'static T> as Gen>::A) == typeid(u32);
{}

lem blanket1() req true; ens typeid(<W<u8> as Blanket>::A) == typeid(u8); //~should_fail
{}
lem blanket2() req true; ens typeid(<char as Blanket>::A) == typeid(u32);
{}

lem num1() req true; ens typeid(<u8 as Num>::A) == typeid(u8); //~should_fail
{}
lem num2() req true; ens typeid(<u8 as Num>::A) == typeid(u16); //~should_fail
{}

lem clo1() req true; ens typeid(<() as Clo>::A) == typeid(u8); //~should_fail
{}
lem clo2() req true; ens typeid(<char as Clo>::A) == typeid(u32);
{}
lem clo3() req true; ens typeid(<E as Clo>::A) == typeid(u16);
{}

@*/

unsafe fn use_e(_e: E)
//@ req true;
//@ ens true;
{}

fn main() {}
