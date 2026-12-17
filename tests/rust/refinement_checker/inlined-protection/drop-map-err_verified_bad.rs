// Like drop_orig.rs, for `Result::map_err`
pub fn f<S>(o: Result<u8, u32>, p: Result<u8, u32>, s: S, tick: fn()) -> (Result<u8, u32>, Result<u8, u32>) {
    let c0 = move |x: u32| -> u32 { return x; #[allow(unreachable_code)] { let _y = &s; x } };
    let c1 = |x: u32| -> u32 { return x };
    let a = Result::map_err(o, c1);
    tick();
    let b = Result::map_err(p, c0);
    (a, b)
}
fn main() {}
