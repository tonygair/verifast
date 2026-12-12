// The associated types of this crate's impls of a trait of another crate: `<W<T> as Iterator>::Item` is `*const T`.

pub struct W<T> { p: *const T }

impl<T> Iterator for W<T> {
    type Item = *const T;
    fn next(&mut self) -> Option<*const T> { None }
}

pub struct Bytes { n: usize }

impl Iterator for Bytes {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }
}

unsafe fn generic<T>(w: W<T>) -> *const T
//@ req true;
//@ ens exists::< <W<T> as std::iter::Iterator>::Item>(result);
{
    //@ close exists::< <W<T> as std::iter::Iterator>::Item>(w.p);
    w.p
}

unsafe fn concrete(b: u8) -> u8
//@ req true;
//@ ens exists::< <Bytes as std::iter::Iterator>::Item>(result) &*& result == b;
{
    //@ close exists::< <Bytes as std::iter::Iterator>::Item>(b);
    b
}

// (That nothing is known of the item type of another iterator is checked in extern_trait_assoc_type_fail.rs: it is a type error, after
// which VeriFast would not verify the functions of this file.)

// VeriFast does not tell the self types of these impls apart, so nothing is known of their items (G190).
pub struct P<T> { p: *const T }

impl Iterator for P<*const u8> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }
}

impl Iterator for P<*mut u8> {
    type Item = u16;
    fn next(&mut self) -> Option<u16> { None }
}

impl Iterator for P<u8> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }
}

impl Iterator for P<std::cell::UnsafeCell<u8>> {
    type Item = u16;
    fn next(&mut self) -> Option<u16> { None }
}

impl Iterator for P<u32> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> { None }
}

/*@

lem raw_ptr1() req true; ens typeid(<P<*u8> as std::iter::Iterator>::Item) == typeid(u8); //~should_fail
{}
lem raw_ptr2() req true; ens typeid(<P<*u8> as std::iter::Iterator>::Item) == typeid(u16); //~should_fail
{}
// UnsafeCell<u8> is a type of its own (G266 stages 3 and 4), so the impls for P<u8> and P<UnsafeCell<u8>> no longer clash.
lem cell1() req true; ens typeid(<P<u8> as std::iter::Iterator>::Item) == typeid(u8);
{}
lem cell2() req true; ens typeid(<P<u8> as std::iter::Iterator>::Item) == typeid(u16); //~should_fail
{}
lem no_clash() req true; ens typeid(<P<u32> as std::iter::Iterator>::Item) == typeid(u32);
{}

@*/

fn main() {}
