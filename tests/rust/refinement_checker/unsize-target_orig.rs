pub trait A { fn f(&self) {} }
pub trait B { fn f(&self) {} }
impl A for u8 {}
impl B for u8 {}

pub fn coerce(x: &u8) {
    let _y: &dyn A = x;
}

fn main() {}
