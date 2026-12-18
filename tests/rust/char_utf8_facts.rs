// `char_utf8` (prelude_core.rsspec) is std's encoder written out. For a Unicode scalar value it is valid UTF-8 and one
// sequence: its length is `char_len_utf8`, 1 to 4, and its lead byte says so. This was an assumption in the spec of
// `char::encode_utf8`; here it is proved from the definitions. The should_fail lines check that the lemma says no more
// than it should.

#![allow(dead_code)]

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

@*/

// Should pass: the bytes `encode_utf8` writes are valid UTF-8, by the lemma.
unsafe fn encode_valid(c: char)
//@ req is_unicode_scalar_value(c) == true;
//@ ens true;
{
    //@ char_utf8_facts(c);
    //@ assert is_valid_utf8(char_utf8(c)) == true;
}

// Should fail: the lemma does not make every encoding one byte long.
unsafe fn not_one_byte(c: char)
//@ req is_unicode_scalar_value(c) == true;
//@ ens true;
{
    //@ char_utf8_facts(c);
    //@ assert length(char_utf8(c)) == 1; //~should_fail
}

// Should fail: the lemma is for Unicode scalar values only (a surrogate is not one).
unsafe fn surrogate(c: char)
//@ req c as u32 == 0xD800;
//@ ens true;
{
    //@ char_utf8_facts(c); //~should_fail
}

fn main() {}
