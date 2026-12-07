// The size of a closure that captures something can depend on the type and const arguments of the items that it is in, so these are part of
// its type (G257). When they were not, `stride::<u8>` and `stride::<u16>` below were proved to return the same number. They return 1 and 2.

#![allow(dead_code)]

unsafe fn stride<T: Copy>(x: T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, std_closure_args_<T, ()>>>();
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn same_type()
//@ req true;
//@ ens true;
{
    let m = stride::<u8>(0);
    let n = stride::<u8>(1);
    if m != n { *(8 as *mut u8) = 1; }
}

unsafe fn other_type()
//@ req true;
//@ ens true;
{
    let m = stride::<u8>(0);
    let n = stride::<u16>(0);
    if m != n { *(8 as *mut u8) = 1; } //~should_fail
}

// The type cannot be given without the arguments, or with those of another instance.
unsafe fn no_args<T: Copy>(x: T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, ()>>(); //~should_fail
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn other_args<T: Copy>(x: T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, std_closure_args_<u8, ()>>>(); //~should_fail
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

// A const argument
unsafe fn stride_const<const N: usize>(x: [u8; N]) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, std_closure_args_<N, ()>>>();
{
    let c = move || { let _y = x; };
    let a = [c, c];
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn same_const(x: [u8; 1], y: [u8; 1])
//@ req true;
//@ ens true;
{
    let m = stride_const::<1>(x);
    let n = stride_const::<1>(y);
    if m != n { *(8 as *mut u8) = 1; }
}

unsafe fn other_const(x: [u8; 1], y: [u8; 2])
//@ req true;
//@ ens true;
{
    let m = stride_const::<1>(x);
    let n = stride_const::<2>(y);
    if m != n { *(8 as *mut u8) = 1; } //~should_fail
}

// The arguments of the impl come first, then those of the fn. Lifetimes are left out.
struct S<'a, T> { x: &'a T }

impl<'a, T: Copy> S<'a, T> {
    unsafe fn stride<'b, U: Copy>(x: T, y: U, _z: &'b u8) -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, std_closure_args_<T, std_closure_args_<U, ()>>>>();
    {
        let c = move || { let _x = x; let _y = y; };
        let a = [c, c];
        let p = &raw const a[0] as usize;
        let q = &raw const a[1] as usize;
        q - p
    }

    unsafe fn swapped<U: Copy>(x: T, y: U) -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<std_opaque_closure_<{closure 0}, std_closure_args_<U, std_closure_args_<T, ()>>>>(); //~should_fail
    {
        let c = move || { let _x = x; let _y = y; };
        let a = [c, c];
        let p = &raw const a[0] as usize;
        let q = &raw const a[1] as usize;
        q - p
    }
}

// A closure that is never made: the size of its type matters all the same.
unsafe fn never_made<T: Copy>(x: T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<std::option::Option<std_opaque_closure_<{closure 0}, std_closure_args_<T, ()>>>>();
{
    let mut a = [None, None];
    if false { a[0] = Some(move || { let _y = x; }); }
    let p = &raw const a[0] as usize;
    let q = &raw const a[1] as usize;
    q - p
}

unsafe fn never_made_other_type()
//@ req true;
//@ ens true;
{
    let m = never_made::<u8>(0);
    let n = never_made::<u16>(0);
    if m != n { *(8 as *mut u8) = 1; } //~should_fail
}

fn main() {}
