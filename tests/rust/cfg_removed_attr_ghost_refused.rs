// A ghost command between an attribute and the code that it is for: the attribute would be that of the ghost command's
// tag, so `#[cfg(kani)]` would remove the tag and rustc-verifast would compile the `return 0;` that rustc removes (real
// rustc: f returns 1). Refused. Other shapes: cfg_removed/attr_*.rs. See cfg_removed_ghost.rs.

fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    #[cfg(kani)]
    /*@ assert true; @*/ //~should_fail
    return 0;
    #[allow(unreachable_code)]
    1
}

fn main() {
    let _ = f();
}
