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
// G284: `unsafe impl It for W<UnsafeCell<u8>>` (W<u8>'s lookalike) is now refused at the impl, as an UnsafeCell is in its header (see
// send_sync_obligations/impl_header_cell_*.rs); before that, calls of it were refused. So it is no longer here.
unsafe fn a() -> usize
//@ req true;
//@ ens result == 123;
{ <W<*const u8> as It>::g() * 100 + <W<*mut u8> as It>::g() * 10 + <W<u8> as It>::g() }
unsafe fn c() -> usize
//@ req true;
//@ ens result == 1; //~should_fail
{ <W<*mut u8> as It>::g() }
fn main() {}
