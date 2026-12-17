pub struct S { a: usize, b: usize, c: usize }

pub unsafe fn field(s: &mut S, n: usize) {
    unsafe { *(&raw mut s.b).cast::<usize>() = n; }
}

pub fn local(n: usize) -> usize {
    let mut s = S { a: n, b: 0, c: 0 };
    let p = &raw mut s.b;
    unsafe { *p = n; }
    s.b
}

pub unsafe fn const_ptr(s: &mut S) -> *const usize {
    &raw const s.a
}

fn main() {}
