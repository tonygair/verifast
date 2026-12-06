// Std specs of `str::ceil_char_boundary` and `str::floor_char_boundary`: the result is a char boundary of the
// string's bytes (`is_char_boundary`, the fixpoint `str::get_unchecked`'s spec uses), within the bounds the
// std docs give. The bytes must be valid UTF-8 and are returned unchanged.

unsafe fn ceil(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& i <= result &*& result <= s.len() &*& is_char_boundary(bs, result) == true;
{
    s.ceil_char_boundary(i)
}

unsafe fn floor(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result <= i &*& is_char_boundary(bs, result) == true;
{
    s.floor_char_boundary(i)
}

// Past the end, both return the length.
unsafe fn past_end(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& s.len() < i;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let a = s.ceil_char_boundary(i);
    let b = s.floor_char_boundary(i);
    assert!(a == b);
    a
}

// "closest" is not stated: the ceiling is not claimed to be the index itself, even on a boundary.
unsafe fn ceil_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len() &*& is_char_boundary(bs, i) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i; //~should_fail
{
    s.ceil_char_boundary(i)
}

// The floor is not above the index.
unsafe fn floor_above(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& i < result; //~should_fail
{
    s.floor_char_boundary(i)
}

// Without the bytes being valid UTF-8, no call.
unsafe fn not_utf8(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    s.ceil_char_boundary(i) //~should_fail
}

// Without the bytes, no call.
unsafe fn no_bytes(s: &str, i: usize) -> usize
//@ req true;
//@ ens true;
{
    s.floor_char_boundary(i) //~should_fail
}

fn main() {}
