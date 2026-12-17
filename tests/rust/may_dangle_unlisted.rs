// `#[may_dangle] T` for a type that owns a T: `drop` gives its T to a fn of another crate that is not on the list of those that are known not to look
// inside a T (may_dangle.rs in the exporter). Such a fn can look inside it by specialization.
#![feature(dropck_eyepatch)]

pub struct S<T> { x: T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) { //~should_fail
        //@ assume(false);
        let _name = std::any::type_name::<T>();
    }
}

fn main() {}
