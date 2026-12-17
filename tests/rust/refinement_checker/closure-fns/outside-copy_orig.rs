// The named fn is called outside a copy.
// The original calls a generic fn with a closure.
#![allow(dead_code, unused_variables, non_snake_case)]
use std::marker::PhantomData;

pub struct Node<'a, K, T>(*mut K, usize, PhantomData<(&'a mut K, T)>);

pub struct Pair<'a, K>(Node<'a, K, u8>, Node<'a, K, u16>);

fn apply<'a, K, F: FnOnce(Node<'a, K, u8>, Node<'a, K, u8>) -> R, R>(f: F, x: Node<'a, K, u8>, y: Node<'a, K, u8>) -> R { f(x, y) }

fn put(_x: usize) {}

impl<'a, K: 'a> Pair<'a, K> {
    fn do_it<F: FnOnce(Node<'a, K, u8>, Node<'a, K, u8>) -> R, R, A, B>(self, result: F, a: A, b: B) -> R {
        let parent = self.0;
        let left = Node(self.1.0, self.1.1, PhantomData);
        put(1);
        if left.1 > 3 {
            drop(a);
        }
        put(2);
        result(parent, left)
    }

    pub fn child<A, B>(self, a: A, b: B) -> Node<'a, K, u8> {
        apply(|_parent, child| { put(size_of::<A>()); child }, self.0, Node(self.1.0, self.1.1, PhantomData))
    }
}

fn main() {}
