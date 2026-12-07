// The spec of std::intrinsics::abort: nothing after it runs, and it does not unwind.

#![feature(core_intrinsics)]
#![allow(dead_code, internal_features)]

unsafe fn stops<T>(x: T) -> T
//@ req <T>.own(?t, x);
//@ ens false;
//@ on_unwind_ens false;
{
    std::intrinsics::abort()
}

// What comes before it is checked.
unsafe fn write_before(p: *mut u8)
//@ req true;
//@ ens false;
{
    *p = 1; //~should_fail
    std::intrinsics::abort();
}

// It says nothing about a path that does not reach it.
unsafe fn other_path(c: bool)
//@ req true;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    if c {
        std::intrinsics::abort();
    }
}

fn main() {}
