// verifast_options{ignore_ref_creation}

// Tests for the specs of `u8 as Into<usize>`, `&[u8] == &[u8]`,
// Chars::next_back, str::char_indices and CharIndices::next / next_back in bin/rust/std/lib.rsspec.

fn widen(b: u8) -> usize
//@ req true;
//@ ens result == b;
{
    b.into()
}

fn widen_wrong(b: u8) -> usize
//@ req true;
//@ ens result == b + 1; //~should_fail
{
    b.into()
}

// (`'static`: the erased lifetimes of the operator call are instantiated as `'static` here.)
unsafe fn slices_eq(x: &'static [u8], y: &'static [u8]) -> bool
//@ req [?f1](x as *u8)[..x.len()] |-> ?bs1 &*& [?f2](y as *u8)[..y.len()] |-> ?bs2;
//@ ens [f1](x as *u8)[..x.len()] |-> bs1 &*& [f2](y as *u8)[..y.len()] |-> bs2 &*& result == (bs1 == bs2);
{
    x == y
}

unsafe fn slices_eq_wrong(x: &'static [u8], y: &'static [u8]) -> bool
//@ req [?f1](x as *u8)[..x.len()] |-> ?bs1 &*& [?f2](y as *u8)[..y.len()] |-> ?bs2;
//@ ens [f1](x as *u8)[..x.len()] |-> bs1 &*& [f2](y as *u8)[..y.len()] |-> bs2 &*& result == (x.len() == y.len()); //~should_fail
{
    x == y
}

// The last char of "aé" is 'é'; what remains is "a", valid UTF-8.
unsafe fn last_char(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
{
    let mut chars = s.chars();
    let c = chars.next_back().unwrap_unchecked();
    // The char's length k is fixed by the lead byte at 3 - k: only k == 2 fits.
    //@ let k = char_len_utf8(c);
    //@ if k == 1 { assert utf8_seq_len(nth(2, [0x61, 0xC3, 0xA9])) == 2; }
    //@ if k == 3 { assert utf8_seq_len(nth(0, [0x61, 0xC3, 0xA9])) == 1; }
    //@ if k == 4 { assert false; }
    //@ assert k == 2;
    //@ assert char_utf8(c) == [0xC3, 0xA9];
}

// Only the remaining prefix is claimed valid, with the removed suffix as the char's encoding.
unsafe fn last_char_wrong(s: &str) -> char
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9] &*& char_utf8(result) == [0x61]; //~should_fail
{
    let mut chars = s.chars();
    chars.next_back().unwrap_unchecked()
}

// char_indices over "aé": (0, 'a') from the front, (1, 'é') from the back, then None.
unsafe fn indices(s: &str)
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
{
    let mut it = s.char_indices();
    let (i1, c1) = it.next().unwrap_unchecked();
    //@ assert i1 == 0 &*& char_utf8(c1) == [0x61];
    //@ array_split(s as *u8, 1);
    let (i2, c2) = it.next_back().unwrap_unchecked();
    //@ assert i2 == 1 &*& char_utf8(c2) == [0xC3, 0xA9];
    //@ array_split(s as *u8 + 1, 0);
    let r = it.next();
    //@ assert r == std::option::Option::None;
    //@ array_join(s as *u8 + 1);
    //@ array_join(s as *u8);
}

fn main() {}
