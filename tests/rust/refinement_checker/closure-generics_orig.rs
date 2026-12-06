// Closures whose bodies mention the generic params of the function and the impl block they are in.
fn pair<T>(o: Option<T>) -> Option<(T, u32)> {
    o.map(|x| (x, 1))
}

struct S<A> {
    a: A,
}

impl<A> S<A> {
    fn opt<T>(o: Option<(T, A)>) -> Option<(A, T, u32)> {
        o.map(|x| (x.1, x.0, 1))
    }
}

fn main() {}
