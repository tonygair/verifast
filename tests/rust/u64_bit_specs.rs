// verifast_options{ignore_unwind_paths}

// u64::leading_zeros and carrying_mul can be called. Their specs say nothing about the result.

unsafe fn calls(x: u64, y: u64) -> u32
//@ req true;
//@ ens true;
{
    let (_lo, _hi) = x.carrying_mul(y, 0);
    x.leading_zeros()
}

unsafe fn zeros_of_zero() -> u32
//@ req true;
//@ ens result == 64; //~should_fail
{
    0u64.leading_zeros()
}

unsafe fn low_half() -> u64
//@ req true;
//@ ens result == 6; //~should_fail
{
    let (lo, _hi) = 2u64.carrying_mul(3, 0);
    lo
}

fn main() {}
