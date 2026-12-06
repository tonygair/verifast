// Before G190 this verified without the line that should fail, and the program crashed: VeriFast does not tell W<u8> and
// W<UnsafeCell<u8>> apart, so `<W<u8> as It>::Item` was both Free and Never, which made those equal.

use std::cell::UnsafeCell;
pub trait It { type Item; }
pub struct W<T> { p: *const T }

pub struct Free { x: u8 }    // anyone can make one
pub struct Never { x: u8 }   // nobody can make one
//@ pred <Free>.own(t, v) = true;
//@ pred <Never>.own(t, v) = false;

impl It for W<u8> { type Item = Free; }
impl It for W<UnsafeCell<u8>> { type Item = Never; }

/*@
lem own_eq<X, Y>(t: thread_id_t)
    req typeid(X) == typeid(Y) &*& <X>.own(t, ?x);
    ens <Y>.own(t, ?y);
{
}
@*/

pub fn unreachable() {
    let x = Free { x: 0 };
    //@ close <Free>.own(_t, x);
    //@ assert typeid(Free) == typeid(Never); //~should_fail
    //@ own_eq::<Free, Never>(_t);
    //@ open <Never>.own(_t, _);
    let p = 8usize as *mut u8;
    unsafe { *p = 1; }
}

fn main() { unreachable(); }
