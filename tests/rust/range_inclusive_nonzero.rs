// verifast_options{ignore_unwind_paths}

// Specs of RangeInclusive<usize>, NonZero::new and NonZero<usize>::into (G99).

use std::num::NonZero;

unsafe fn last(a: usize, b: usize) -> usize
//@ req a <= b &*& b < usize::MAX;
//@ ens result == b;
{
    let mut s = a;
    let mut range = a..=b;
    for i in range {
        /*@
        req iter |-> ?r &*& std::ops::RangeInclusive_past(r) == b + 1 &*&
            a <= std::ops::RangeInclusive_first(r) &*& std::ops::RangeInclusive_first(r) <= b + 1 &*&
            s == if std::ops::RangeInclusive_first(r) == a { a } else { std::ops::RangeInclusive_first(r) - 1 };
        ens iter |-> ?r1 &*& s == b;
        @*/
        s = i;
    }
    s
}

unsafe fn first() -> Option<usize>
//@ req true;
//@ ens result == std::option::Option::Some(3);
{
    let mut range = 3..=3;
    range.next()
}

unsafe fn second() -> Option<usize>
//@ req true;
//@ ens result == std::option::Option::None;
{
    let mut range = 3..=3;
    range.next();
    range.next()
}

unsafe fn empty() -> Option<usize>
//@ req true;
//@ ens result == std::option::Option::None;
{
    let mut range = 3..=2;
    range.next()
}

// The end is included.
unsafe fn end_is_included() -> Option<usize>
//@ req true;
//@ ens result == std::option::Option::None; //~should_fail
{
    let mut range = 3..=3;
    range.next()
}

unsafe fn consistent(a: usize, b: usize)
//@ req true;
//@ ens false; //~should_fail
{
    let mut range = a..=b;
    range.next();
    range.next();
}

unsafe fn nonzero(n: usize) -> usize
//@ req true;
//@ ens result == n;
{
    NonZero::new(n).unwrap().into()
}

// Since Ch30, NonZero::new is None exactly when the value is 0.
unsafe fn nonzero_is_some(n: usize) -> bool
//@ req n != 0;
//@ ens result == true;
{
    match NonZero::new(n) { Some(_) => true, None => false }
}

unsafe fn nonzero_of_zero_is_some(n: usize) -> bool
//@ req n == 0;
//@ ens result == true; //~should_fail
{
    match NonZero::new(n) { Some(_) => true, None => false }
}

unsafe fn nonzero_consistent(n: usize)
//@ req true;
//@ ens false; //~should_fail
{
    let nz = NonZero::new(n);
}

// The specs are for usize only.
unsafe fn range_u8()
//@ req true;
//@ ens true;
{
    let _range = 3u8..=3; //~should_fail
}

unsafe fn nonzero_i8()
//@ req true;
//@ ens true;
{
    let _n = NonZero::new(3i8); //~should_fail
}

fn main() {}
