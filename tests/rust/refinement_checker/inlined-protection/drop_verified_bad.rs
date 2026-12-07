// SOUNDNESS (G332): `Option::map` drops the closure it is given, and with it `s`, also if the option is None. So it matters which call gets which.
pub fn f<S>(o: Option<u32>, p: Option<u32>, s: S, tick: fn()) -> (Option<u32>, Option<u32>) {
    let c0 = move |x: u32| -> u32 { return x; #[allow(unreachable_code)] { let _y = &s; x } };
    let c1 = |x: u32| -> u32 { return x };
    let a = Option::map(o, c1);
    tick();
    let b = Option::map(p, c0);
    (a, b)
}
fn main() {}
