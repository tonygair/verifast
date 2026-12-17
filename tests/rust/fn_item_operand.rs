// A function item passed for a generic parameter (as `Weak::upgrade` passes `checked_increment` to `try_update`)
// used to crash the translator ("Todo: Functions as operand in rvalues are not supported yet"), so nothing in the
// crate was verified. The call is now rejected like a call that passes a closure, and the rest of the crate is
// verified as usual.

fn half(n: usize) -> usize {
    n / 2
}

fn pass_fn_item(o: Option<usize>) -> Option<usize> {
    o.map(half) //~should_fail
}

unsafe fn inc_exact(n: usize) -> Option<usize>
//@ req n < 10;
//@ ens result == std::option::Option::Some(n + 1);
{
    Some(n + 1)
}

unsafe fn call_directly(n: usize) -> Option<usize>
//@ req n < 10;
//@ ens result == std::option::Option::Some(n + 1);
{
    unsafe { inc_exact(n) }
}

unsafe fn wrong_claim(n: usize) -> Option<usize>
//@ req n < 10;
//@ ens result == std::option::Option::Some(n); //~should_fail
{
    unsafe { inc_exact(n) }
}

fn main() {}
