// `alloc(Layout::new::<T>()) as *mut T` has a rule of its own. Like the spec of alloc, it needs a T whose size is not 0 (G324).

#![allow(dead_code)]
use std::alloc::{alloc, Layout};

struct Unit;
struct Units { a: Unit, b: (), c: [u32; 0] }
struct Node<T> { next: *mut Node<T>, value: T }
struct Outer<T> { unit: Unit, node: Node<T> }
struct Wrapper<T> { value: T }
struct Array { unit: Unit, elems: [u16; 3] }
struct ConstArray<const N: usize> { elems: [u16; N] }

unsafe fn unit()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Unit>()) as *mut Unit; //~should_fail
    std::process::abort();
}

unsafe fn units()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Units>()) as *mut Units; //~should_fail
    std::process::abort();
}

unsafe fn any<T>()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<T>()) as *mut T; //~should_fail
    std::process::abort();
}

unsafe fn wrapper<T>()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Wrapper<T>>()) as *mut Wrapper<T>; //~should_fail
    std::process::abort();
}

unsafe fn const_array<const N: usize>()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<ConstArray<N>>()) as *mut ConstArray<N>; //~should_fail
    std::process::abort();
}

unsafe fn any_with_size<T>()
//@ req 1 <= std::mem::size_of::<T>();
//@ ens true;
{
    let p = alloc(Layout::new::<T>()) as *mut T;
    std::process::abort();
}

unsafe fn wrapper_with_size<T>()
//@ req 1 <= std::mem::size_of::<T>();
//@ ens true;
{
    let p = alloc(Layout::new::<Wrapper<T>>()) as *mut Wrapper<T>;
    std::process::abort();
}

unsafe fn const_array_with_size<const N: usize>()
//@ req 1 <= int_of_const(typeid(N));
//@ ens true;
{
    let p = alloc(Layout::new::<ConstArray<N>>()) as *mut ConstArray<N>;
    std::process::abort();
}

unsafe fn number()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<u64>()) as *mut u64;
    std::process::abort();
}

unsafe fn character()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<char>()) as *mut char;
    std::process::abort();
}

// The size of T does not matter here, because of the pointer.
unsafe fn node<T>()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Node<T>>()) as *mut Node<T>;
    std::process::abort();
}

unsafe fn outer<T>()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Outer<T>>()) as *mut Outer<T>;
    std::process::abort();
}

unsafe fn array()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<Array>()) as *mut Array;
    std::process::abort();
}

fn main() {}
