// A struct field (or other place) of type `*mut [T]` holds a fat pointer. Its points-to gives the pointer, with its
// length, and no permission to access the elements.

struct Chunks<T> {
    v: *mut [T],
    size: usize,
}

unsafe fn get<T>(c: *mut Chunks<T>) -> *mut [T]
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& result == v;
{
    unsafe { (*c).v }
}

unsafe fn set<T>(c: *mut Chunks<T>, w: *mut [T])
//@ req (*c).v |-> _;
//@ ens (*c).v |-> w;
{
    unsafe { (*c).v = w; }
}

unsafe fn len<T>(c: *mut Chunks<T>) -> usize
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& result == v.len();
{
    unsafe { (*c).v.len() }
}

unsafe fn no_permission(c: *mut Chunks<u8>) -> u8
//@ req (*c).v |-> ?v &*& 1 <= v.len();
//@ ens (*c).v |-> v;
{
    unsafe { *((*c).v as *mut u8) } //~should_fail
}

unsafe fn set_unowned<T>(c: *mut Chunks<T>, w: *mut [T])
//@ req true;
//@ ens true;
{
    unsafe { (*c).v = w; } //~should_fail
}

unsafe fn wrong_len<T>(c: *mut Chunks<T>) -> usize
//@ req (*c).v |-> ?v;
//@ ens (*c).v |-> v &*& result == v.len() + 1; //~should_fail
{
    unsafe { (*c).v.len() }
}

fn main() {}
