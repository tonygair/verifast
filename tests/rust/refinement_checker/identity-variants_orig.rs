// SOUNDNESS (G355): E has two variants that are both called A.
#![feature(decl_macro)]
macro_rules! mk {
    ($e:ident $f:ident $a:ident) => {
        pub enum $e { A(u8), $a(u8) }
        pub fn $f() -> $e { let r = $e::A(1); r }
    };
}
macro call($m:ident $e:ident $f:ident $a:ident) { $m!($e $f $a); }
call!(mk E f A);
fn main() {}
