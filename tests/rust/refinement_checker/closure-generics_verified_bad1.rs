// Closures whose bodies mention the generic params of the function and the impl block they are in.
fn pair<T>(o: Option<T>) -> Option<(T, u32)> {
    o.map(|x| { let n = 2; (x, n) }) // another value
}

struct S<A> {
    a: A,
}

impl<A> S<A> {
    fn opt<T>(o: Option<(T, A)>) -> Option<(A, T, u32)> {
        o.map(|x| { let n = 1; (x.1, x.0, n) })
    }
}

fn main() {}
