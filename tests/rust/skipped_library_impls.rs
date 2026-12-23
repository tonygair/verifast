// Run with -skip_specless_fns. Verified code relies on these skipped impls of library traits: on the contract of the trait's fn, if it has one,
// and on Drop::drop when it drops a value. VeriFast does not check them, so it must list each of them, whatever the self type is (G381):
// "9 impls of library trait fns skipped".
#![allow(dead_code)]

pub struct Even { v: u32 }
//@ pred <Even>.own(t, e) = e.v % 2 == 0;

pub struct S { n: u32 }
pub enum E { A, B }
pub struct G<T> { t: T }

impl Iterator for S {
    type Item = Even;
    fn next(&mut self) -> Option<Even> { Some(Even { v: 1 }) }
    // Not listed: it has no contract.
    fn size_hint(&self) -> (usize, Option<usize>) { (0, None) }
}

impl Iterator for E {
    type Item = Even;
    fn next(&mut self) -> Option<Even> { Some(Even { v: 1 }) }
}

impl<T> Iterator for G<T> {
    type Item = Even;
    fn next(&mut self) -> Option<Even> { Some(Even { v: 1 }) }
}

impl Into<Even> for S {
    fn into(self) -> Even { Even { v: 1 } }
}

// The library's `impl Into<Even> for E` calls this.
impl From<E> for Even {
    fn from(_: E) -> Even { Even { v: 1 } }
}

impl Drop for Even {
    fn drop(&mut self) { unsafe { std::hint::assert_unchecked(self.v == 7) } }
}

impl Drop for E {
    fn drop(&mut self) { unsafe { std::hint::assert_unchecked(false) } }
}

fn outer() {
    struct Local;
    impl Drop for Local {
        fn drop(&mut self) { unsafe { std::hint::assert_unchecked(false) } }
    }
}

// Listed: Clone::clone has a contract (bin/rust/std/lib.rsspec, Ch16), which generic code relies on.
impl Clone for S {
    fn clone(&self) -> S { S { n: 0 } }
}

unsafe fn generic<T: Into<Even>>(x: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, x);
//@ ens thread_token(currentThread) &*& true;
{
    let e: Even = x.into();
    //@ open <Even>.own(currentThread, e);
    std::hint::assert_unchecked(e.v % 2 == 0);
    std::mem::forget(e);
}

fn main() {}
