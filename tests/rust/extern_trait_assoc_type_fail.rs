// Nothing is known of the item type of an arbitrary iterator. See extern_trait_assoc_type.rs.

pub struct W<T> { p: *const T }

impl<T> Iterator for W<T> {
    type Item = *const T;
    fn next(&mut self) -> Option<*const T> { None }
}

unsafe fn other<I: Iterator, T>(w: W<T>) -> *const T
//@ req true;
//@ ens exists::< <I as std::iter::Iterator>::Item>(result); //~should_fail
{
    w.p
}

fn main() {}
