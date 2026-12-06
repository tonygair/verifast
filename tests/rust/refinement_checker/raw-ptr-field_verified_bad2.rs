pub struct S { a: usize, b: usize, c: usize }

pub unsafe fn field(s: &mut S, n: usize) {
    let p = &raw mut s.b;
    let q = unsafe { p.cast::<usize>() };
    unsafe { *q = n; }
}

pub fn local(n: usize) -> usize {
    let mut s = S { a: n, b: 0, c: 0 };
    let p = &raw mut s.c;
    unsafe { *p = n; }
    let r = s.b;
    r
}

pub unsafe fn const_ptr(s: &mut S) -> *const usize {
    let p = &raw const s.a;
    p
}

fn main() {}
