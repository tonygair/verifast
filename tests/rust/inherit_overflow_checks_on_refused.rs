// ch16 G-A. Run with -C debug-assertions=on (so overflow checks on): an overflow in a fn with
// `#[rustc_inherit_overflow_checks]` panics. What is refused.
#![feature(rustc_attrs)]

// The overflow is claimed impossible, but it panics.
#[rustc_inherit_overflow_checks]
fn add_no_panic(a: u8, b: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false; //~should_fail
{
    a + b
}

// The panic is claimed to leave a wrong fact.
#[rustc_inherit_overflow_checks]
fn sub_panic_fact(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == a - b;
//@ on_unwind_ens a > b; //~should_fail
{
    a - b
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
