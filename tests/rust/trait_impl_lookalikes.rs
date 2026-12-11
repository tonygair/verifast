use std::cell::UnsafeCell;
pub unsafe trait It {
    unsafe fn g() -> usize;
    //@ req true;
    //@ ens true;
}
pub struct W<T> { p: *const T }
unsafe impl It for W<*const u8> {
    unsafe fn g() -> usize
    //@ req true;
    //@ ens result == 1;
    { 1 }
}
unsafe impl It for W<*mut u8> {
    unsafe fn g() -> usize
    //@ req true;
    //@ ens result == 2;
    { 2 }
}
unsafe impl It for W<u8> {
    unsafe fn g() -> usize
    //@ req true;
    //@ ens result == 3;
    { 3 }
}
unsafe impl It for W<UnsafeCell<u8>> {
    unsafe fn g() -> usize
    //@ req true;
    //@ ens result == 4;
    { 4 }
}
unsafe fn a() -> usize
//@ req true;
//@ ens result == 123;
{ <W<*const u8> as It>::g() * 100 + <W<*mut u8> as It>::g() * 10 + <W<u8> as It>::g() }
// Since G284's repair, a call with an UnsafeCell in its generic arguments is refused.
unsafe fn b() -> usize
//@ req true;
//@ ens result == 4;
{ <W<UnsafeCell<u8>> as It>::g() } //~should_fail
unsafe fn c() -> usize
//@ req true;
//@ ens result == 1; //~should_fail
{ <W<*mut u8> as It>::g() }
unsafe fn d() -> usize
//@ req true;
//@ ens result == 3;
{ <W<UnsafeCell<u8>> as It>::g() } //~should_fail
fn main() {}
