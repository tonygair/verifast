// A loop spec (`/*@ req ..; ens ..; @*/`) at the start of the body of a `while`, `while let` or `for` loop.
// It applies at the loop's head, i.e. before the condition is evaluated, or before the iterator's `next` is
// called and the pattern is matched. Locals that the loop spec does not mention (such as the temporaries
// that hold the range of a `for` loop) are framed out.

unsafe fn pick(i: usize, n: usize) -> Option<usize>
//@ req true;
//@ ens result == if i < n { std::option::Option::Some(i) } else { std::option::Option::None };
//@ on_unwind_ens false;
{
    if i < n { Some(i) } else { None }
}

unsafe fn count_while(n: usize) -> usize
//@ req true;
//@ ens result == n;
//@ on_unwind_ens false;
{
    let mut i = 0;
    while i < n {
        /*@
        req i <= n;
        ens i == n;
        @*/
        i += 1;
    }
    i
}

unsafe fn last_while_let(n: usize) -> usize
//@ req 0 < n;
//@ ens result == n - 1;
//@ on_unwind_ens false;
{
    let mut i = 0;
    let mut s = 0;
    while let Some(a) = pick(i, n) {
        /*@
        req i <= n &*& (i == 0 || s == i - 1);
        ens i == n &*& s == n - 1;
        @*/
        s = a;
        i = i + 1;
    }
    s
}

unsafe fn last_for(a: usize, b: usize) -> usize
//@ req a < b;
//@ ens result == b - 1;
//@ on_unwind_ens false;
{
    let mut s = a;
    for i in a..b {
        /*@
        req iter |-> ?r &*& r.end == b &*& a <= r.start &*& (r.start == a || s == r.start - 1);
        ens iter |-> ?r1 &*& r1.end == b &*& if r.start < b { s == b - 1 } else { s == old_s };
        @*/
        s = i;
    }
    s
}

unsafe fn find_for(n: usize, x: usize) -> usize
//@ req true;
//@ ens result <= n;
//@ on_unwind_ens false;
{
    let mut k = n;
    for i in 0..n {
        /*@
        req iter |-> ?r &*& r.end == n &*& k == n;
        ens iter |-> _ &*& k <= n;
        @*/
        if i == x {
            k = i;
            break;
        }
        if i == 7 {
            continue;
        }
    }
    k
}

// The loop spec is checked at the loop's head, before the condition is evaluated.
unsafe fn count_while_pre_before_condition(n: usize) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    while i < n {
        /*@
        req i < n; //~should_fail
        ens true;
        @*/
        i += 1;
    }
    i
}

unsafe fn last_for_wrong_post(a: usize, b: usize) -> usize
//@ req a < b;
//@ ens result == b; //~should_fail
//@ on_unwind_ens false;
{
    let mut s = a;
    for i in a..b {
        /*@
        req iter |-> ?r &*& r.end == b &*& a <= r.start &*& (r.start == a || s == r.start - 1);
        ens iter |-> ?r1 &*& r1.end == b &*& if r.start < b { s == b - 1 } else { s == old_s };
        @*/
        s = i;
    }
    s
}

unsafe fn count_while_wrong_loop_post(n: usize) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    while i < n {
        /*@
        req i <= n;
        ens i == n + 1; //~should_fail
        @*/
        i += 1;
    }
    i
}

// The body consumes a chunk that the loop spec's precondition gives it and that its postcondition does not return.
unsafe fn for_body_leaks(p: *mut u8, n: usize)
//@ req *p |-> _;
//@ ens true;
//@ on_unwind_ens false;
{
    for i in 0..n {
        /*@ req iter |-> ?r &*& *p |-> _; //~should_fail
        ens iter |-> _;
        @*/
        *p = 0;
    }
}

fn main() {}
