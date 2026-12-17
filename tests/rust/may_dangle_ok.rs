// Shapes of `#[may_dangle] T` that are accepted: T has no bounds other than Sized, ?Sized and auto traits, and the type owns a T.
// (The bodies are not the point here.)
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![allow(incomplete_features)]
use std::marker::PhantomData;
use std::ptr::NonNull;

// As LinkedList: the T is in a node, owned by a PhantomData<Box<Node<T>>>.
struct Node<T> { next: Option<NonNull<Node<T>>>, element: T }
pub struct List<T> { head: Option<NonNull<Node<T>>>, marker: PhantomData<Box<Node<T>>> }
unsafe impl<#[may_dangle] T> Drop for List<T> {
    fn drop(&mut self) {
        //@ assume(false);
    }
}

// As Arc: ?Sized, owned by a PhantomData of a struct around it, and a second parameter with a bound, which is not marked.
pub trait Alloc { fn free(&self); }
struct Inner<T: ?Sized> { count: usize, data: T }
pub struct Shared<T: ?Sized, A: Alloc> { ptr: NonNull<Inner<T>>, marker: PhantomData<Inner<T>>, alloc: A }
unsafe impl<#[may_dangle] T: ?Sized, A: Alloc> Drop for Shared<T, A> {
    fn drop(&mut self) {
        //@ assume(false);
    }
}

// An auto trait; a T in a tuple in a field.
pub struct Pair<T: Send> { x: (u8, T) }
unsafe impl<#[may_dangle] T: Send> Drop for Pair<T> {
    fn drop(&mut self) {
        //@ assume(false);
    }
}

// The crate uses specialization, but no destructor can reach it.
trait Look { fn look(); }
impl<T> Look for T { default fn look() {} }
impl Look for u8 { fn look() {} }
fn not_called_from_drop<T>() { T::look() }

fn main() {}
