// A closure in a length is not in the list of items, nor is what is in the closure: here, a crate that is linked.
pub fn f() -> u32 {
    let _x: [u8; { let _c = || { extern crate alloc7 as _; }; 1 }] = [0];
    1
}
