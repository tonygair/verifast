// In a spec, a type path may start with `str` (as in core's `str::pattern`); a bare `str` is still the type `str`.

mod str {
    pub struct P {
        pub x: i32,
    }
}

unsafe fn get(p: *mut str::P) -> i32
//@ req (*p).x |-> ?v;
//@ ens (*p).x |-> v &*& result == v &*& p as *mut str::P == p;
{
    (*p).x
}

unsafe fn as_ptr(s: *const str) -> *const str
//@ req true;
//@ ens result == s as *const str;
{
    s
}

unsafe fn get_wrong(p: *mut str::P) -> i32
//@ req (*p).x |-> ?v;
//@ ens (*p).x |-> v &*& result == v + 1; //~should_fail
{
    (*p).x
}

fn main() {}
