// Like drop_orig.rs, for `Option::unwrap_or_else`
pub fn f<S>(o: Option<u32>, p: Option<u32>, s: S, tick: fn()) -> (u32, u32) {
    let c0 = move || -> u32 { return 7; #[allow(unreachable_code)] { let _y = &s; 7 } };
    let c1 = || -> u32 { return 7 };
    let a = Option::unwrap_or_else(o, c1);
    tick();
    let b = Option::unwrap_or_else(p, c0);
    (a, b)
}
fn main() {}
