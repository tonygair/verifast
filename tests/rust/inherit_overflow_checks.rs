// ch16 G-A. A fn with `#[rustc_inherit_overflow_checks]` has MIR's checked operators (`AddWithOverflow` etc., then an
// overflow `Assert`). With overflow checks (here: -C debug-assertions=on) an overflow panics; without them it wraps.
// Run with -C debug-assertions=on and =off: both pass. See inherit_overflow_checks_on_refused.rs and
// inherit_overflow_checks_off_refused.rs for what is refused.
#![feature(rustc_attrs)]

// No overflow: the sum, in both builds.
#[rustc_inherit_overflow_checks]
unsafe fn add_checked(a: u8, b: u8) -> u8
//@ req a as u16 + b as u16 <= 255;
//@ ens result == a + b;
//@ on_unwind_ens false;
{
    a + b
}

// An overflow panics (with overflow checks) or wraps (without). The contract holds for both builds.
#[rustc_inherit_overflow_checks]
fn add_any(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == if a as u16 + b as u16 <= 255 { a + b } else { a as u16 + b as u16 - 256 };
//@ on_unwind_ens a as u16 + b as u16 > 255;
{
    a + b
}

#[rustc_inherit_overflow_checks]
fn sub_any(a: i8, b: i8) -> i8
//@ req true;
//@ ens result == if -128 <= a - b && a - b <= 127 { a - b } else if a - b > 127 { a - b - 256 } else { a - b + 256 };
//@ on_unwind_ens a - b < -128 || 127 < a - b;
{
    a - b
}

// A product that overflows wraps to some value of the type; one that does not is exact.
#[rustc_inherit_overflow_checks]
fn mul_any(a: u8) -> u8
//@ req true;
//@ ens if a <= 127 { result == a * 2 } else { true };
//@ on_unwind_ens a > 127;
{
    a * 2
}

// The pattern of Enumerate::__iterator_get_unchecked: an index plus a count, no bound in the contract.
struct Counter { count: usize }

#[rustc_inherit_overflow_checks]
unsafe fn at(p: *const Counter, idx: usize) -> usize
//@ req [?q](*p).count |-> ?c;
//@ ens [q](*p).count |-> c &*& if c + idx <= usize::MAX { result == c + idx } else { true };
//@ on_unwind_ens [q](*p).count |-> c &*& c + idx > usize::MAX;
{
    (*p).count + idx
}

fn main() {}
