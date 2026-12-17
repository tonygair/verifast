// Like drop_orig.rs, for `Result::map`
pub fn f<S>(o: Result<u32, u8>, p: Result<u32, u8>, s: S, tick: fn()) -> (Result<u32, u8>, Result<u32, u8>) {
    let c0 = move |x: u32| -> u32 { return x; #[allow(unreachable_code)] { let _y = &s; x } };
    let c1 = |x: u32| -> u32 { return x };
    let a = Result::map(o, c1);
    tick();
    let b = Result::map(p, c0);
    (a, b)
}
fn main() {}
