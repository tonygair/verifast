// verifast_options{ignore_unwind_paths allow_should_fail allow_dead_code}

// SOUNDNESS. `==` on NonNull: "not equal" doesn't mean "different addresses". Two variables that live one after the other can have the same address, and the
// compiler may still decide that pointers to them are unequal. With the old spec, `f` verified, and it crashed at opt-level 2.
use std::ptr::NonNull;

unsafe fn same(x: usize, y: usize) -> bool
//@ req true;
//@ ens result == (x == y);
{
    x == y
}

unsafe fn touch(p: *mut u64, k: *const u64) -> u64
//@ req *p |-> ?v &*& [?q](*k |-> ?w);
//@ ens *p |-> w &*& [q](*k |-> w);
{
    *p = *k;
    *p
}

unsafe fn f(z: *const u8, k: *const u64) -> bool
//@ req [?q](*k |-> ?w);
//@ ens [q](*k |-> w);
{
    let n1: NonNull<u64>;
    let x;
    {
        let mut a: u64 = 1;
        let p = &raw mut a;
        //@ points_to_limits(p);
        x = touch(p, k);
        n1 = NonNull::new_unchecked(p);
    }
    let n2: NonNull<u64>;
    let y;
    {
        let mut b: u64 = 2;
        let pb = &raw mut b;
        //@ points_to_limits(pb);
        y = touch(pb, k);
        n2 = NonNull::new_unchecked(pb);
    }
    let e = n1 == n2;
    let p1 = n1.as_ptr();
    let p2 = n2.as_ptr();
    if !e {
        if same(p1.addr(), p2.addr()) {
            let _y = *z; //~should_fail
            return _y == 0;
        }
    }
    x == y
}

// Equal means the same address.
unsafe fn equal<T>(a: NonNull<T>, b: NonNull<T>) -> bool
//@ req true;
//@ ens !result || a.as_ptr() as usize == b.as_ptr() as usize;
{
    a == b
}

// A pointer is equal to itself.
unsafe fn itself<T>(a: NonNull<T>, b: NonNull<T>) -> bool
//@ req a.as_ptr() == b.as_ptr();
//@ ens result == true;
{
    a == b
}

fn main() {}
