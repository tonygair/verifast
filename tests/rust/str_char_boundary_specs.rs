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

// An index within the string that is already a char boundary is returned unchanged, by both.
unsafe fn ceil_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len() &*& is_char_boundary(bs, i) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i;
{
    s.ceil_char_boundary(i)
}

unsafe fn floor_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len() &*& is_char_boundary(bs, i) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i;
{
    s.floor_char_boundary(i)
}

// Both ends of the string are boundaries, so 0 and the length come back unchanged.
unsafe fn ends(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let a = s.floor_char_boundary(0);
    assert!(a == 0);
    s.ceil_char_boundary(s.len())
}

// "closest" in general is still not stated: off a boundary, neither result is claimed to be the index.
unsafe fn ceil_off_boundary_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len() &*& is_char_boundary(bs, i) == false;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i; //~should_fail
{
    s.ceil_char_boundary(i)
}

unsafe fn floor_off_boundary_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len() &*& is_char_boundary(bs, i) == false;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i; //~should_fail
{
    s.floor_char_boundary(i)
}

// Off a boundary, the ceiling is not claimed to be the next byte (no "closest").
unsafe fn ceil_off_boundary_next(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i < s.len() &*& is_char_boundary(bs, i) == false;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i + 1; //~should_fail
{
    s.ceil_char_boundary(i)
}

// Past the end, the index is not returned (the length is).
unsafe fn past_end_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& s.len() < i;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i; //~should_fail
{
    s.ceil_char_boundary(i)
}

// The identity case needs the index to be a boundary: a bare in-bounds index does not give it.
unsafe fn floor_in_bounds_is_index(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == i; //~should_fail
{
    s.floor_char_boundary(i)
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
