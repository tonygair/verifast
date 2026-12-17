// One text makes a private and a public fn. The private one may become unsafe, but not the public one.
macro_rules! mk { ($v:vis $n:ident) => {
    $v unsafe fn $n(x: u8) -> u8 { x }
} }
mk!(pub(crate) a);
mk!(pub b);
