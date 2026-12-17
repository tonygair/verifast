#![feature(decl_macro)]
macro_rules! mk {
    ($f:ident $t:ident) => {
        pub fn $f<T, $t>(a: &[u8; 2]) -> u8 {
            let n = std::mem::size_of::<$t>();
            unsafe { *(a as *const [u8; 2] as *const u8).add(n) }
        }
    };
}
macro call($m:ident $f:ident $t:ident) { $m!($f $t); }
call!(mk f T);
fn main() {}
