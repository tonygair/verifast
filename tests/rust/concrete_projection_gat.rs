// A generic associated type whose own generic params are lifetimes, defined in a trait impl for a concrete type
// (`impl Pat for char { type S<'a> = CS<'a>; }`): `<char as Pat>::S<'x>` is CS<'x>, for every 'x, so a spec can use
// the fields of an `S<'a>` result.

pub struct CS<'a> {
    h: &'a u8,
    n: u8,
}

pub struct Other<'a> {
    h: &'a u8,
    m: u8,
}

pub unsafe trait Pat: Sized {
    type S<'a>;
    unsafe fn into_s<'a>(self, h: &'a u8) -> Self::S<'a>;
}

unsafe impl Pat for char {
    type S<'a> = CS<'a>;
    unsafe fn into_s<'a>(self, h: &'a u8) -> Self::S<'a>
    //@ req true;
    //@ ens result.h == h &*& result.n == 7;
    {
        CS { h, n: 7 }
    }
}

pub unsafe trait Pat2: Sized {
    type S<'a>;
    unsafe fn into_s2<'a>(self, h: &'a u8) -> Self::S<'a>;
}

// `<bool as Pat2>::S<'a>` is CS<'a>, not Other<'a>: it has no field `m`.
unsafe impl Pat2 for bool {
    type S<'a> = CS<'a>;
    unsafe fn into_s2<'a>(self, h: &'a u8) -> Self::S<'a>
    //@ req true;
    //@ ens result.m == 7; //~should_fail
    {
        CS { h, n: 7 }
    }
}

fn main() {}
