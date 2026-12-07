// Keywords before a `!` that is not that of a macro call, and a macro with such a variable: the fns outside can still change (G421).
macro_rules! item { ($i:item) => { $i } }
macro_rules! call { ($match:ident) => {
    $match! {
        fn f(x: u8) -> u8 { x }
    }
} }
call!(item);

pub fn g(a: bool, b: bool) -> u8 {
    let r = if !(a && b) { f(1) } else { 2 };
    r
}

pub fn h(a: bool, b: bool) -> bool {
    match !(a || { fn k(x: bool) -> bool { let r = x; r } k(b) }) { true => false, false => true }
}
