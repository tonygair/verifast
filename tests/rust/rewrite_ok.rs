// Ghost commands that the checks for G234 must not refuse.

struct S { a: i32, b: i32 }

unsafe fn in_macro_rule(p: *mut i32)
//@ req *p |-> _;
//@ ens *p |-> 3;
{
    macro_rules! set {
        ($p:expr, $v:expr) => {
            //@ assert true;
            *$p = $v;
        };
    }
    set!(p, 3);
}

unsafe fn after_value(p: *mut i32) -> i32
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    let x = *p /*@ assert true; @*/;
    let s = S { a: x /*@ assert true; @*/, b: 1 };
    if !(s.b == 1) {
        return x /*@ assert true; @*/;
    }
    #[allow(unused_variables)]
    let y = 0;
    //@ assert true;
    s.a /*@ assert true; @*/
}

unsafe fn bare_return()
//@ req true;
//@ ens true;
{
    return /*@ assert true; @*/;
}

fn main() {}
