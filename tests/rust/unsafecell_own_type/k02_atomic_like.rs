// verifast_options{ignore_ref_creation}
// CONTROL, must verify today and after stage 3. The Ch7 shape, simplified: `struct Atomic<T> { v: UnsafeCell<T::Storage> }`, whose own is
// the Storage's own of the field; new and into_inner. (Writes through get() are in k01. A raw
// std::ptr::write of the field is refused today by G284's call refusal, since its generic argument is the cell: see x03.)
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub trait Prim { type Storage: Copy; }
pub struct U32Prim {}
impl Prim for U32Prim { type Storage = u32; }

// The marker makes Atomic not Send, so this control needs no Send lemma (Ch7's Atomic is Send; that part is not what stage 3 touches).
pub struct Atomic<T: Prim> { v: UnsafeCell<T::Storage>, _not_send: std::marker::PhantomData<*mut u8> }

/*@
pred<T> <Atomic<T>>.own(t, a) = < <T as Prim>::Storage>.own(t, a.v);

lem Atomic_drop<T>()
    req <Atomic<T>>.own(?t, ?a);
    ens < <T as Prim>::Storage>.own(t, a.v);
{
    open <Atomic<T>>.own(t, a);
}
@*/

impl<T: Prim> Atomic<T> {
    pub fn new(x: T::Storage) -> Atomic<T> {
        let a = Atomic { v: UnsafeCell::new(x), _not_send: std::marker::PhantomData };
        //@ close <Atomic<T>>.own(_t, a);
        a
    }

    pub fn into_inner(self) -> T::Storage {
        //@ open <Atomic<T>>.own(_t, self);
        self.v.into_inner()
    }
}

fn main() {}
