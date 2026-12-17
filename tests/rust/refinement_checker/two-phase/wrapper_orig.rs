// Honest copies with an extra two-phase reborrow: a wrapper around a method, and a closure in a local.
pub struct Counter(usize);
impl Counter {
    pub fn add(&mut self, n: usize) {
        self.0 += n
    }
}
pub struct Pair {
    pub counter: Counter,
    pub n: usize,
}
pub fn f(pair: &mut Pair) {
    pair.counter.add(1);
}
pub fn g(pair: &Pair) -> usize {
    let mut counter = Counter(0);
    counter.add(pair.n);
    counter.0
}
pub fn h<F: FnMut(usize)>(mut f: F, p: *const usize) {
    unsafe { f(*p.add(1)) }
}
fn main() {
    let mut pair = Pair { counter: Counter(1), n: 2 };
    f(&mut pair);
    g(&pair);
    let a = [3, 4];
    h(|n| f(&mut Pair { counter: Counter(n), n }), a.as_ptr());
}
