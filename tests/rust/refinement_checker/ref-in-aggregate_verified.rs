pub fn f<P: FnMut(&usize) -> bool>(mut p: P, a: usize, b: usize) -> bool {
    let x = a;
    let y = b;
    let r = p(&x);
    r
}

fn main() {}
