// Specs in `impl<T> [T]` (now accepted by the .rsspec parser): `[T]::get` and `[T]::get_unchecked` with a
// `usize` index, and `[T]::iter`. Reading through the returned reference needs the element's points-to
// chunk, split off the slice's array chunk.

unsafe fn get_or_zero(s: &[u8], i: usize) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& if i < s.len() { result == nth(i, bs) } else { result == 0 };
{
    if i < s.len() {
        //@ array_split(s as *u8, i);
        //@ drop_n_plus_one(i, bs);
        //@ open array::<u8>(s as *u8 + i, _, _);
        let r = match s.get(i) {
            Some(&b) => b,
            None => 0,
        };
        //@ close [f]array::<u8>(s as *u8 + i, s.len() - i, drop(i, bs));
        //@ array_join(s as *u8);
        r
    } else {
        match s.get(i) {
            Some(&b) => b,
            None => 0,
        }
    }
}

unsafe fn get_unchecked_first(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& 0 < s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == nth(0, bs);
{
    //@ open array::<u8>(s as *u8, _, _);
    let r = *s.get_unchecked(0);
    //@ close [f]array::<u8>(s as *u8, s.len(), bs);
    r
}

fn iter_len(s: &[u8]) -> usize
//@ req true;
//@ ens result == s.len();
{
    let _it = s.iter();
    s.len()
}

// get_unchecked requires the index to be in bounds.
unsafe fn get_unchecked_oob(s: &[u8]) -> *const u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    s.get_unchecked(s.len()) //~should_fail
}

// get returns None out of bounds.
unsafe fn get_oob(s: &[u8], i: usize) -> bool
//@ req i == s.len();
//@ ens result == true; //~should_fail
{
    s.get(i).is_some()
}

fn main() {}
