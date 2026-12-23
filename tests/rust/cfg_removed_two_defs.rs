// Two definitions of f, one per setting of `kani`; only one is compiled, and its contract is the one used.
// Without flags `kani` is not set: x == 0. With -rustc_args "--cfg kani": x == 1 (see the KANI marks below; the
// testsuite runs this file both ways). See cfg_removed_two_defs_refused.rs.

#[cfg(kani)]
fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    1
}

#[cfg(not(kani))]
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    0
}

#[cfg(kani)]
fn expected() -> i32
//@ req true;
//@ ens result == 1;
{
    1
}

#[cfg(not(kani))]
fn expected() -> i32
//@ req true;
//@ ens result == 0;
{
    0
}

fn main() {
    let x = f();
    let e = expected();
    //@ assert x == e;
}
