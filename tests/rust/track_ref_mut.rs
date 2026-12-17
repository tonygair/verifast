// -track_ref_mut (second trial for G235): a `&mut` to a single value that is made from a `&mut` also takes the permission, and gives it back when it is
// ended. Not tracked: a borrow directly after the `&mut` expression that made the reference, if that is the reference's only use. VeriFast ends a reference
// itself if it is passed to a call whose result can't hold it, and else the proof does.
// Run with -track_ref_mut -ignore_unwind_paths -allow_should_fail -allow_dead_code. Not covered: slices, str, a `&mut` made from a local, and a `&mut` that
// is copied (ptr::read).

struct P { a: u8, b: u8 }
struct H<'a> { r: &'a u8, n: u8 }
struct R { p: *mut u8 }

unsafe fn set(x: &mut u8)
//@ req *x |-> _;
//@ ens *x |-> 5;
{
    *x = 5;
}

unsafe fn set_n<'a>(h: &mut H<'a>)
//@ req *h |-> ?v;
//@ ens *h |-> ?w &*& w.r == v.r &*& w.n == 5;
{
    //@ open_points_to(h);
    h.n = 5;
    //@ close_points_to(h);
}

// The result is a new reference, made from h.
unsafe fn pass<'a, 'b>(h: &'b mut H<'a>) -> &'b mut H<'a>
//@ req *h |-> ?v;
//@ ens *result |-> v &*& ref_mut_end_token::<H<'a>>(result, h);
{
    h
}

unsafe fn to_raw(x: &mut u8) -> *mut u8
//@ req *x |-> ?v;
//@ ens *x |-> v &*& result == x;
{
    x as *mut u8
}

unsafe fn to_struct(x: &mut u8) -> R
//@ req *x |-> ?v;
//@ ens *x |-> v &*& result.p == x;
{
    R { p: x as *mut u8 }
}

// ---- Accepted

unsafe fn ok_calls(x: &mut u8)
//@ req *x |-> ?v;
//@ ens *x |-> 5;
{
    set(x);
    set(x);
}

unsafe fn ok_chain(x: &mut u8)
//@ req *x |-> ?v;
//@ ens *x |-> 2;
{
    let y = &mut *x;
    let z = &mut *y;
    *z = 2;
}

unsafe fn ok_two_parts(s: &mut P)
//@ req (*s).a |-> ?v &*& (*s).b |-> ?w;
//@ ens (*s).a |-> 1 &*& (*s).b |-> 2;
{
    let f = &mut s.a;
    let g = &mut s.b;
    *g = 2;
    *f = 1;
}

// The inserted ends are for types with a lifetime.
unsafe fn ok_two_lifetimes<'a, 'b>(x: &mut H<'a>, y: &mut H<'b>)
//@ req *x |-> ?v &*& *y |-> ?w;
//@ ens *x |-> ?v1 &*& *y |-> ?w1 &*& v1.n == 5 &*& w1.n == 5;
{
    set_n(x);
    set_n(y);
    set_n(x);
    set_n(y);
}

// These results can hold the reference, so the proof ends it.
unsafe fn ok_by_hand<'a>(h: &mut H<'a>)
//@ req *h |-> ?v;
//@ ens *h |-> ?w;
{
    let p = pass(h);
    //@ end_ref_mut::<H<'a>>(p);
    //@ end_ref_mut_::<H<'a>>();
    let q = pass(h);
    //@ end_ref_mut::<H<'a>>(q);
    //@ end_ref_mut_::<H<'a>>();
}

unsafe fn ok_struct_result(x: &mut u8)
//@ req *x |-> ?v;
//@ ens *x |-> 1;
{
    let r = to_struct(x);
    let p = r.p;
    *p = 2;
    //@ end_ref_mut_::<u8>();
    *x = 1;
}

// ---- Refused

// y is moved from x, and the borrow is the only use of y. But p was made from x.
unsafe fn bad_moved(x: &mut u8)
//@ req *x |-> ?v;
//@ ens true;
{
    let p = x as *mut u8;
    let y = x;
    let z = &mut *y;
    *z = 1;
    *p = 2; //~should_fail
    *z = 3;
}

// The proof ends d, and *p is written. Then the borrow is the only use of d.
unsafe fn bad_ended(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let d = &mut *p;
    //@ end_ref_mut(d as *u8);
    *p = 2;
    let q = &mut *d as *mut u8; //~should_fail
}

unsafe fn bad_same_part(s: &mut P)
//@ req (*s).a |-> ?v &*& (*s).b |-> ?w;
//@ ens true;
{
    let q = &mut s.a as *mut u8;
    let g = &mut s.a; //~should_fail
    *q = 1;
}

// y is borrowed from twice.
unsafe fn bad_chain(x: &mut u8)
//@ req *x |-> ?v;
//@ ens true;
{
    let y = &mut *x;
    let q = &mut *y as *mut u8;
    let z = &mut *y; //~should_fail
    *q = 1;
}

// The borrow is the only use of x in the text, but it comes round twice.
unsafe fn bad_loop(x: &mut u8)
//@ req *x |-> ?v;
//@ ens true;
{
    let mut q: *mut u8 = std::ptr::null_mut();
    let mut i = 0;
    loop {
        //@ inv *x |-> ?v1 &*& 0 <= i &*& i <= 1 &*& i == 0 || q == x as *mut u8;
        let y = &mut *x;
        if i == 1 {
            *q = 1; //~should_fail
            break;
        }
        q = y as *mut u8;
        i = 1;
    }
}

unsafe fn bad_raw_result(x: &mut u8)
//@ req *x |-> ?v;
//@ ens true;
{
    let p = to_raw(x);
    //@ end_ref_mut_::<u8>();
    *x = 1;
    *p = 2; //~should_fail
}

unsafe fn bad_struct_result(x: &mut u8)
//@ req *x |-> ?v;
//@ ens true;
{
    let r = to_struct(x);
    let p = r.p;
    //@ end_ref_mut_::<u8>();
    *x = 1;
    *p = 2; //~should_fail
}

unsafe fn bad_wrong_lifetime<'a, 'b>(h: &mut H<'a>, other: &mut H<'b>)
//@ req *h |-> ?v;
//@ ens true;
{
    let p = pass(h);
    //@ end_ref_mut_::<H<'b>>(); //~should_fail
    let q = h as *mut H<'a>;
}

fn main() {}
