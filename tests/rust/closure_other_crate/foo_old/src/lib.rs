pub fn mk() -> impl Copy { let x = 0u64; move || { let _y = x; } }
