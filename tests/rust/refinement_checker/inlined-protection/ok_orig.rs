// Closures whose calls may be inlined although they are given references, and one whose call is not inlined in either version.
#![allow(dead_code)]
#[derive(Clone, Copy)]
pub struct P { a: u32, b: u16 }

impl P { fn half(&self) -> u32 { self.a / 2 } }

// The capture is borrowed right before the call.
pub fn capture(o: Option<usize>, p: &P) -> Option<(u32, usize)> {
    o.map(|x| (p.half(), x))
}

pub unsafe fn trusted<'a>(o: Option<(usize, usize)>, s: &'a str) -> Option<&'a str> {
    o.map(|(a, b)| unsafe { s.get_unchecked(a..b) })
}

// The closure reads all of `*x`.
pub fn parameter(o: Option<&P>) -> Option<usize> {
    o.map(|x| { let y = *x; usize::from(y.b) })
}

// No references: the closure may do anything.
pub unsafe fn raw(o: Option<*mut u32>, q: *mut u32) -> Option<()> {
    o.map(move |x| unsafe { *x = 1; *q = 2; })
}

// Not inlined, but the closure is the same one. The rest of the fn differs.
pub unsafe fn same(o: Option<&mut u32>, q: *mut u32, n: u32) -> Option<()> {
    let m = n;
    o.map(move |x| unsafe { *x = m; *q = 2; })
}

fn main() {}
