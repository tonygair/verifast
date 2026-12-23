// See cfg_removed_attr_ghost_refused.rs: the attribute is that of a `let` (real rustc: f returns 1).
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    let x = 1;
    #[cfg(kani)]
    /*@ assert true; @*/ //~should_fail
    let x = 0;
    x
}

fn main() {
    let _ = f();
}
