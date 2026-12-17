pub struct Counter(usize);
impl Counter {
    pub fn add(&mut self, n: usize) {
        self.0 += n
    }
}
fn add__VeriFast_wrapper(counter: &mut Counter, n: usize) {
    counter.add(n)
}
fn add_moved__VeriFast_wrapper(counter: &mut Counter, n: usize) {
    { counter }.add(n)
}
pub struct Pair {
    pub counter: Counter,
    pub n: usize,
}
pub fn f(pair: &mut Pair) {
    add__VeriFast_wrapper(&mut pair.counter, 1);
}
pub fn g(pair: &Pair) -> usize {
    let mut counter = Counter(0);
    add_moved__VeriFast_wrapper(&mut counter, pair.n);
    counter.0
}
pub fn h<F: FnMut(usize)>(mut f: F, p: *const usize) {
    unsafe { (&mut f)(*p.add(1)) }
}
fn main() {
    let mut pair = Pair { counter: Counter(1), n: 2 };
    f(&mut pair);
    g(&pair);
    let a = [3, 4];
    h(|n| f(&mut Pair { counter: Counter(n), n }), a.as_ptr());
}
