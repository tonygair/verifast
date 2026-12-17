// `x & m` with a constant mask m >= 0 lies in [0, m]. In Rust, a MIR constant is a cast of a literal
// to the operand type, so the bounds must be derived for that form too.

fn mask_low6(byte: u8) -> u8
//@ req true;
//@ ens result <= 63;
{
    byte & 0x3f
}

// The constant on the left.
fn mask_low4_left(x: u32) -> u32
//@ req true;
//@ ens result <= 15;
{
    0x0f & x
}

// The bound is used by the overflow check: 63 + 192 = 255.
fn add_masked(byte: u8) -> u8
//@ req true;
//@ ens true;
{
    (byte & 0x3f) + 192
}

// A signed operand: the result is still in [0, m].
fn mask_signed(x: i32) -> i32
//@ req true;
//@ ens 0 <= result &*& result <= 7;
{
    x & 7
}

// Mask 1 also gives the parity.
fn low_bit(x: u64) -> u64
//@ req true;
//@ ens result == x % 2;
{
    x & 1
}

fn mask_too_tight(byte: u8) -> u8
//@ req true;
//@ ens result <= 62; //~should_fail
{
    byte & 0x3f
}

// A mask that is not a constant gives no bound beyond the type's.
fn add_masked_var(byte: u8, m: u8) -> u8
//@ req true;
//@ ens true;
{
    (byte & m) + 192 //~should_fail
}

fn main() {}
