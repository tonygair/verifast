// SOUNDNESS (G348): an attribute macro gets the text of the item. It can take the field's name and make `#[path = "file.rs"] mod part;` of it. It can be a
// macro of another crate, so it doesn't matter whether this crate has the feature macro_attr. (There is no crate `dep`: the output isn't used here.)

#[macro_export]
macro_rules! m { () => { #[$crate::dep::at] pub struct S { path: u8 } } } //~should_fail

fn main() {}
