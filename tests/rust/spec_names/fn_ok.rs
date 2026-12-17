// Names of spec files that fns, methods, fields and local variables can have: VeriFast does not use these pure functions in the code of
// fn bodies, or the item has another path (G248).
struct S {
    ptr_len: usize,
}

impl S {
    unsafe fn create_ref(&self) -> usize
    //@ req (*self).ptr_len |-> ?n;
    //@ ens (*self).ptr_len |-> n &*& result == n;
    {
        self.ptr_len
    }
}

mod m {
    pub unsafe fn create_ref(x: u8) -> u8
    //@ req true;
    //@ ens result == x;
    {
        x
    }
}

unsafe fn length(x: usize) -> usize
//@ req true;
//@ ens result == x;
{
    x
}

unsafe fn f(p: *const u8) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> v &*& result == v;
{
    let returning = *p;
    let unwinding = m::create_ref(returning);
    let ptr_len = length(3);
    //@ assert ptr_len == 3 &*& length(cons(1, nil)) == 1;
    unwinding
}

fn main() {}
