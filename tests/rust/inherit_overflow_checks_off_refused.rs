// ch16 G-A. Run with -C debug-assertions=off (so overflow checks off): an overflow in a fn with
// `#[rustc_inherit_overflow_checks]` wraps, and does not panic. What is refused.
#![feature(rustc_attrs)]

// The overflow is claimed impossible (the unwrapped sum), but it wraps.
#[rustc_inherit_overflow_checks]
fn add_exact(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == a + b; //~should_fail
//@ on_unwind_ens true;
{
    a + b
}

// The wrapped value is claimed wrong.
#[rustc_inherit_overflow_checks]
unsafe fn sub_wrapped(a: u8, b: u8) -> u8
//@ req a < b;
//@ ens result == a - b + 255; //~should_fail
//@ on_unwind_ens true;
{
    a - b
}

// A product that overflows wraps to a value nothing is known about: claiming one is refused.
#[rustc_inherit_overflow_checks]
unsafe fn mul_wrapped(a: u8) -> u8
//@ req a == 200;
//@ ens result == 144; //~should_fail
//@ on_unwind_ens true;
{
    a * 2
}

// Without the attribute, an overflow is refused, as before.
fn add_plain(a: u8, b: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    a + b //~should_fail
}

fn main() {}
