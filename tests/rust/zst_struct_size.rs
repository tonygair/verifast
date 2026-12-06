// A Rust struct can be zero-sized: `size_of::<W<()>>() == 0` below (checked with rustc). VeriFast used to assume
// every struct has a positive size, so it treated the null write below as dead code and verified it.
struct W<T> {
    x: T,
}

struct Empty;

fn zst_size_nonneg() -> usize
//@ req true;
//@ ens result >= 0;
{
    std::mem::size_of::<W<()>>()
}

fn zst_size_positive_claim() -> usize
//@ req true;
//@ ens result > 0; //~should_fail
{
    std::mem::size_of::<W<()>>()
}

fn empty_size_positive_claim() -> usize
//@ req true;
//@ ens result > 0; //~should_fail
{
    std::mem::size_of::<Empty>()
}

fn reachable_null_write() -> usize
//@ req true;
//@ ens true;
{
    let n = std::mem::size_of::<W<()>>();
    if n == 0 {
        let p = n as *mut u8;
        unsafe { *p = 1; } //~should_fail
    }
    n
}

fn main() {}
