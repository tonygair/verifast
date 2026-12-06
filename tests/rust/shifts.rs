// `>>` and `<<` (MIR BinOp::Shr and BinOp::Shl) on integers. Rust has no integer promotion: the result
// has the type of the left operand. `x >> n` is VeriFast's shiftright, whose value is within the type's
// bounds. `x << n` drops the bits shifted out, as in Rust (it does not overflow): the result is truncated
// to the type, and is the exact product when that fits. Both require n < the bit width.

unsafe fn shr(x: u64, n: u32) -> u64
//@ req n < 64;
//@ ens 0 <= result &*& result <= 18446744073709551615;
{
    x >> n
}

unsafe fn shl3(x: u64) -> u64
//@ req x <= 1000;
//@ ens result == x * 8;
{
    x << 3
}

unsafe fn shl_u8(x: u8, n: u32) -> u8
//@ req n < 8;
//@ ens 0 <= result &*& result <= 255;
{
    x << n
}

// (Shifting a negative value is still rejected, as in C.)
unsafe fn shl_i32(x: i32) -> i32
//@ req 0 <= x;
//@ ens -2147483648 <= result &*& result <= 2147483647;
{
    x << 4
}

fn mask(a: u64, b: u32) -> u64
//@ req true;
//@ ens true;
{
    if b < 64 { (1 << b) | a } else { a }
}

// The bits shifted out are dropped, so the result is not 2 * x.
unsafe fn shl_drops_bits(x: u8) -> u8
//@ req x == 255;
//@ ens result == 510; //~should_fail
{
    x << 1
}

fn main() {}
