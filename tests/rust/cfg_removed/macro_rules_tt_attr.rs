// As macro_rules_rep_attr.rs, with the attribute passed as two tts, `#` and `[cfg(kani)]`.
macro_rules! m { ($h:tt $a:tt) => {
    fn f() -> i32
    //@ req true;
    //@ ens result == 0;
    {
        $h $a /*@ assert true; @*/ //~should_fail
        { return 0; }
        1
    }
} }
m!(# [cfg(kani)]);
fn main() { let _ = f(); }
