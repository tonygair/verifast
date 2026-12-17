// Another fn gives the generic fn another closure, and uses the same copy.
// The verified version has a named fn in place of the closure, and a copy of the generic fn that calls it.
#![allow(dead_code, unused_variables, non_snake_case)]
use std::marker::PhantomData;

pub struct Node<'a, K, T>(*mut K, usize, PhantomData<(&'a mut K, T)>);

pub struct Pair<'a, K>(Node<'a, K, u8>, Node<'a, K, u16>);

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
        self.do_it__VeriFast_specialized_child(a, b)
    }

    fn child__VeriFast_closure<A, B>(_parent: Node<'a, K, u8>, child: Node<'a, K, u8>) -> Node<'a, K, u8> {
        put(size_of::<A>());
        child
    }

    fn do_it__VeriFast_specialized_child<A, B>(self, a: A, b: B) -> Node<'a, K, u8> {
        let parent = self.0;
        let left = Node(self.1.0, self.1.1, PhantomData);
        put(1);
        if left.1 > 3 {
            drop(a);
        }
        put(2);
        Self::child__VeriFast_closure::<A, B>(parent, left)
    }
}

impl<'a, K: 'a> Pair<'a, K> {
    pub fn parent<A, B>(self, a: A, b: B) -> Node<'a, K, u8> {
        self.do_it__VeriFast_specialized_child(a, b)
    }
}

fn main() {}
