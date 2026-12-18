// verifast_options{ignore_ref_creation}

// Tests for the specs of `u8 as Into<usize>`, `&[u8] == &[u8]`,
// Chars::next_back, str::char_indices and CharIndices::next / next_back in bin/rust/std/lib.rsspec.
// That a char from `next_back` starts at a lead byte giving its length is no longer in those specs: the lemmas below
// prove it from the definitions.

/*@

// The base-64 digits of a natural number: dividing by 64 twice is dividing by 4096, and so on.
lem utf8_div64(x: i32)
    req 0 <= x;
    ens x / 64 / 64 == x / 4096 &*& x / 4096 / 64 == x / 262144 &*&
        x == x / 64 * 64 + x % 64 &*& 0 <= x % 64 &*& x % 64 < 64 &*&
        x / 64 == x / 4096 * 64 + x / 64 % 64 &*& 0 <= x / 64 % 64 &*& x / 64 % 64 < 64 &*&
        x / 4096 == x / 262144 * 64 + x / 4096 % 64 &*& 0 <= x / 4096 % 64 &*& x / 4096 % 64 < 64 &*&
        0 <= x / 262144;
{
    div_rem_nonneg(x, 64);
    div_rem_nonneg(x / 64, 64);
    div_rem_nonneg_unique(x, 4096, x / 64 / 64, x / 64 % 64 * 64 + x % 64);
    div_rem_nonneg(x / 4096, 64);
    div_rem_nonneg_unique(x, 262144, x / 4096 / 64, x / 4096 % 64 * 4096 + x / 64 % 64 * 64 + x % 64);
}

// A number below m is its own remainder modulo m.
lem utf8_small_mod(q: i32, m: i32)
    req 0 <= q &*& q < m;
    ens q % m == q;
{
    div_rem_nonneg_unique(q, m, 0, q);
}

// The digits of a four-byte code, up to 0x10FFFF: the lead digit is 0 to 4, and the next one is in range for it.
lem utf8_four_bytes(x: i32)
    req 0x10000 <= x &*& x <= 0x10FFFF;
    ens x / 262144 % 16 == x / 262144 &*& 0 <= x / 262144 &*& x / 262144 <= 4 &*&
        (x / 262144 != 0 || 16 <= x / 4096 % 64) &*& (x / 262144 < 4 || x / 4096 % 64 <= 15);
{
    utf8_div64(x);
    utf8_small_mod(x / 262144, 16);
    if x / 262144 < 4 {
    } else {
        assert x / 4096 % 64 <= 15;
    }
}

// std's encoder (char_utf8) gives, for a Unicode scalar value, valid UTF-8 that is one sequence of `char_len_utf8` bytes,
// 1 to 4, whose lead byte says that length.
lem char_utf8_facts(c: char)
    req is_unicode_scalar_value(c) == true;
    ens length(char_utf8(c)) == char_len_utf8(c) &*& 1 <= char_len_utf8(c) &*& char_len_utf8(c) <= 4 &*&
        is_valid_utf8(char_utf8(c)) == true &*& utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c);
{
    let x = c as u32;
    utf8_div64(x);
    if x < 0x80 {
    } else if x < 0x800 {
        utf8_small_mod(x / 64, 64);
        assert 0xC2 <= 0xC0 + x / 64 % 64;
        assert is_valid_utf8(char_utf8(c)) == true;
    } else if x < 0x10000 {
        assert x / 4096 < 16;
        utf8_small_mod(x / 4096, 32);
        if x / 4096 == 0 {
            assert 32 <= x / 64 % 64;
        }
        if x / 4096 == 13 {
            assert x / 64 % 64 <= 31;
        }
        assert is_valid_utf8(char_utf8(c)) == true;
    } else {
        utf8_four_bytes(x);
    }
}

// The char that `Chars::next_back` decodes ends the bytes, so the byte where it starts is a lead byte that gives its length.
lem char_back_lead(c: char, bs: list<u8>, n: i32)
    req is_unicode_scalar_value(c) == true &*& 0 <= n &*& n <= length(bs) &*& drop(n, bs) == char_utf8(c);
    ens utf8_seq_len(nth(n, bs)) == char_len_utf8(c) &*& n + char_len_utf8(c) == length(bs);
{
    char_utf8_facts(c);
    length_drop(n, bs);
    drop_n_plus_one(n, bs);
}

@*/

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
    //@ char_utf8_facts(c);
    //@ char_back_lead(c, [0x61, 0xC3, 0xA9], 3 - k);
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
