// An array place that is used as a value is the contents of the array, wherever the value goes (G246).

struct S {
    n: u8,
    a: [u8; 2],
}

unsafe fn expect_1_2(_x: [u8; 2])
//@ req Array_elems(_x) == cons(1, cons(2, nil));
//@ ens true;
//@ on_unwind_ens false;
{}

// Results

unsafe fn ret_expr(c: u8) -> [u8; 2]
//@ req true;
//@ ens Array_elems(result) == cons(c, cons(2, nil));
//@ on_unwind_ens false;
{
    [c, 2]
}

unsafe fn ret_local(c: u8) -> [u8; 2]
//@ req true;
//@ ens result == Array_of_elems::<u8, 2>(cons(c, cons(3, nil)));
//@ on_unwind_ens false;
{
    let mut a = [c, 2];
    a[1] = 3;
    a
}

unsafe fn ret_stale(c: u8) -> [u8; 2]
//@ req true;
//@ ens result == Array_of_elems::<u8, 2>(cons(c, cons(2, nil))); //~should_fail
//@ on_unwind_ens false;
{
    let mut a = [c, 2];
    a[1] = 3;
    a
}

unsafe fn ret_param(x: [u8; 2]) -> [u8; 2]
//@ req true;
//@ ens result == x;
//@ on_unwind_ens false;
{
    x
}

unsafe fn ret_empty() -> [u8; 0]
//@ req true;
//@ ens result == Array_of_elems::<u8, 0>(nil);
//@ on_unwind_ens false;
{
    []
}

unsafe fn ret_call() -> [u8; 2]
//@ req true;
//@ ens Array_elems(result) == cons(1, cons(2, nil));
//@ on_unwind_ens false;
{
    let a = ret_expr(1);
    expect_1_2(a);
    let b = ret_param(a);
    expect_1_2(b);
    b
}

unsafe fn ret_option(c: u8) -> Option<[u8; 2]>
//@ req true;
//@ ens result == std::option::Option::Some(Array_of_elems::<u8, 2>(cons(c, cons(2, nil))));
//@ on_unwind_ens false;
{
    let a = [c, 2];
    Some(a)
}

unsafe fn match_option()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    match ret_option(1) {
        Some(a) => expect_1_2(a),
        None => {}
    }
}

// Writes through pointers

unsafe fn write_deref(p: *mut [u8; 2], c: u8)
//@ req array_::<u8>(p as *u8, 2, _);
//@ ens array::<u8>(p as *u8, 2, cons(c, cons(2, nil)));
//@ on_unwind_ens false;
{
    let a = [c, 2];
    *p = a;
}

unsafe fn write_deref_expr(p: *mut [u8; 2], c: u8)
//@ req array_::<u8>(p as *u8, 2, _);
//@ ens array::<u8>(p as *u8, 2, cons(c, cons(2, nil)));
//@ on_unwind_ens false;
{
    *p = [c, 2];
}

unsafe fn write_deref_wrong(p: *mut [u8; 2], c: u8)
//@ req array_::<u8>(p as *u8, 2, _) &*& c == 1;
//@ ens array::<u8>(p as *u8, 2, cons(2, cons(2, nil))); //~should_fail
//@ on_unwind_ens false;
{
    *p = { [c, 2] };
}

unsafe fn ptr_write(p: *mut [u8; 2], c: u8)
//@ req array_::<u8>(p as *u8, 2, _);
//@ ens array::<u8>(p as *u8, 2, cons(c, cons(2, nil)));
//@ on_unwind_ens false;
{
    std::ptr::write(p, [c, 2]);
}

unsafe fn copy_deref(p: *mut [u8; 2], q: *mut [u8; 2])
//@ req array::<u8>(p as *u8, 2, ?es) &*& array_::<u8>(q as *u8, 2, _);
//@ ens array::<u8>(p as *u8, 2, es) &*& array::<u8>(q as *u8, 2, es);
//@ on_unwind_ens false;
{
    *q = *p;
}

unsafe fn read_deref(p: *mut [u8; 2]) -> [u8; 2]
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *p
}

unsafe fn copy_field(s: *mut S, q: *mut [u8; 2])
//@ req array::<u8>(&(*s).a as *u8, 2, cons(1, cons(2, nil))) &*& array_::<u8>(q as *u8, 2, _);
//@ ens array::<u8>(&(*s).a as *u8, 2, _) &*& array::<u8>(q as *u8, 2, cons(1, cons(2, nil)));
//@ on_unwind_ens false;
{
    expect_1_2((*s).a);
    *q = (*s).a;
}

// The address of a local array is aligned for the type of the local only, also if no bytes are read or written.

unsafe fn empty_local() -> [u64; 0]
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let a: [u64; 0] = [];
    let mut b = a;
    b = a;
    b
}

unsafe fn empty_read_at_other_type()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut x = [0u8, 0];
    let p = &raw mut x as *mut [u64; 0];
    let y = *p; //~should_fail
}

unsafe fn empty_write_at_other_type()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut x = [0u8, 0];
    let p = &raw mut x as *mut [u64; 0];
    let a: [u64; 0] = [];
    *p = a; //~should_fail
}

// Arrays in other values

unsafe fn in_array(c: u8)
//@ req c == 1;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut a = [c, 2];
    let mut m = [a];
    expect_1_2(m[0]);
    a[0] = 5;
    expect_1_2(m[0]);
    m[0] = a;
    expect_1_2(m[0]); //~should_fail
}

unsafe fn in_repeat(c: u8)
//@ req c == 1;
//@ ens true;
//@ on_unwind_ens false;
{
    let m = [[c, 2]; 1];
    expect_1_2(m[0]);
}

unsafe fn in_struct_and_tuple(c: u8)
//@ req c == 1;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = [c, 2];
    let s = S { n: 3, a };
    expect_1_2(s.a);
    let t = (a, 5u8);
    expect_1_2(t.0);
    let t2 = t;
    expect_1_2(t2.0);
}

// Generic code, trait methods, transmute, patterns

struct G<T> {
    x: T,
    n: u8,
}

trait Make {
    unsafe fn make(c: u8) -> [u8; 2];
    //@ req true;
    //@ ens Array_elems(result) == cons(c, cons(2, nil));
    //@ on_unwind_ens false;
}

impl Make for S {
    unsafe fn make(c: u8) -> [u8; 2]
    //@ req true;
    //@ ens Array_elems(result) == cons(c, cons(2, nil));
    //@ on_unwind_ens false;
    {
        [c, 2]
    }
}

unsafe fn id<T>(x: T) -> T
//@ req true;
//@ ens result == x;
//@ on_unwind_ens false;
{
    x
}

unsafe fn generic<M: Make>(c: u8)
//@ req c == 1;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = id([c, 2]);
    expect_1_2(a);
    let g = G { x: a, n: 1 };
    expect_1_2(g.x);
    if let Some(y) = id(Some(g.x)) {
        expect_1_2(y);
    }
    expect_1_2(M::make(c));
}

unsafe fn transmuted(c: u8)
//@ req c == 1;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = [c, 2];
    let b = std::mem::transmute::<[u8; 2], [u8; 2]>(a);
    expect_1_2(b);
}

unsafe fn pattern(c: u8) -> u8
//@ req true;
//@ ens result == c;
//@ on_unwind_ens false;
{
    let [x, _y] = [c, 2];
    x
}

// Ghost code

unsafe fn ghost(c: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut a = [c, 2];
    //@ let v0 = a;
    //@ assert Array_elems(v0) == cons(c, cons(2, nil));
    a[1] = 3;
    //@ let v1 = a;
    //@ assert Array_elems(v1) == cons(c, cons(3, nil));
    //@ assert v0 == v1; //~should_fail
}

fn main() {}
