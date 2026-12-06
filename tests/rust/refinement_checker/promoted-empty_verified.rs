#![allow(warnings)]
// `&[]` in a generic fn is a promoted constant. It has no contents that could differ (G134).
pub struct It<'a, T> { r: &'a [T] }
impl<'a, T> It<'a, T> { pub fn new(r: &'a [T]) -> Self { It { r } } }
macro_rules! def {
    ($name:ident) => { impl<T> Default for $name<'_, T> { fn default() -> Self { $name::new(&[]) } } };
}
def!(It);
pub fn shared<'a, T>() -> &'a [T] { let r = &[]; r }
pub fn mutable<'a, T>() -> &'a mut [T] { let r = &mut []; r }
fn main() {}
