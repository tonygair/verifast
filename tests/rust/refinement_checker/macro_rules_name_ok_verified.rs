// The honest twin of macro_rules_name_trait and macro_rules_name_fn: the text in the macro call is the same, and what changes is outside it, or in the
// definition of a macro.
macro_rules! item { ($i:item) => { $i } }
macro_rules! make { () => { fn made(x: u8) -> u8 { let y = x; y } } }
make! {}
mod m {
    use item as macro_rules;
    macro_rules! {
        fn f(x: u8) -> u8 { x }
    }
    pub fn g(x: u8) -> u8 { f(x) }
}
trait Tr {
    unsafe fn f(x: u8) -> u8;
}
unsafe fn h(x: u8) -> u8 { x }

pub fn get(x: u8) -> u8 {
    unsafe { h(made(m::g(x))) }
}
