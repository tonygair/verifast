// Approved 2026-12-15 (T1 fix). Byte 0 of S, read through a `const` that sees S at another type: 2 (rustc puts the u16 field first).
static S: (u8, u16, u8) = (1, 0x0302, 4);

pub unsafe fn f() -> u8 {
    let c: &(u8, u8, u8, u8) = const { unsafe { &*(&raw const S as *const (u8, u8, u8, u8)) } };
    c.0
}

fn main() {}
