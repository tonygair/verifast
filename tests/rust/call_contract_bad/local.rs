// verifast_options{ignore_unwind_paths}
// Must fail: the callee has a body in this crate, which is verified against its own contract only. The alternative here even has a
// body that does something else; a call of `pick` must not be checked with the contract of `pick__alt`.

unsafe fn pick(x: u8) -> u8
//@ req true;
//@ ens result == 0;
{
    0
}

unsafe fn pick__alt(x: u8) -> u8
//@ req true;
//@ ens result == 1;
{
    1
}

unsafe fn caller() -> u8
//@ req true;
//@ ens result == 1;
{
    unsafe { pick(5) } //~contract_pick__alt
}

fn main() {}
