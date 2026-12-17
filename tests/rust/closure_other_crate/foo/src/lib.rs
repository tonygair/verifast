pub fn mk() -> impl Copy { let x = 0u8; move || { let _y = x; } }
