// Two fns with the same path, each with a closure
pub fn pair() -> (impl Copy, impl Copy) {
    let p = { fn h() -> impl Copy { let x = 0u8; move || { let _y = x; } } h() };
    let q = { fn h() -> impl Copy { let x = 0u64; move || { let _y = x; } } h() };
    (p, q)
}
