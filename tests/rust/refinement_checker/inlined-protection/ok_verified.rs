// Closures whose calls may be inlined although they are given references, and one whose call is not inlined in either version.
#![allow(dead_code)]
#[derive(Clone, Copy)]
pub struct P { a: u32, b: u16 }

impl P { fn flip(&self) -> u32 { self.a ^ 1 } }

// The capture is borrowed right before the call.
pub fn capture(o: Option<usize>, p: &P) -> Option<(u32, usize)> {
    let p = &*p;
    match o { None => None, Some(x) => Some((p.flip(), x)) }
}

pub unsafe fn trusted<'a>(o: Option<(usize, usize)>, s: &'a str) -> Option<&'a str> {
    let t = &*s;
    match o { None => None, Some((a, b)) => Some(unsafe { t.get_unchecked(a..b) }) }
}

// The closure reads all of `*x`.
pub fn parameter(o: Option<&P>) -> Option<usize> {
    match o { None => None, Some(x) => Some({ let y = *x; usize::from(y.b) }) }
}

// No references: the closure may do anything.
pub unsafe fn raw(o: Option<*mut u32>, q: *mut u32) -> Option<()> {
    match o { None => None, Some(x) => Some(unsafe { *x = 1; *q = 2; }) }
}

// Not inlined, but the closure is the same one. The rest of the fn differs.
pub unsafe fn same(o: Option<&mut u32>, q: *mut u32, n: u32) -> Option<()> {
    let k = n;
    let m = k;
    o.map(move |x| unsafe { *x = m; *q = 2; })
}

fn main() {}
