pub trait A { fn f(&self) {} }
pub trait B { fn f(&self) {} }
impl A for u8 {}
impl B for u8 {}

pub fn coerce(x: &u8) {
    // The same operand, but the vtable of another trait
    let _y: &dyn B = x;
}

fn main() {}
