// `char::encode_utf8` writes ONE UTF-8 sequence: the length its lead byte encodes is the char's length. This used to be
// assumed in the spec of `encode_utf8`; now the spec only says it writes `char_utf8(c)`, and the lemmas below prove it.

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

unsafe fn enc_len(c: char, dst: &mut [u8])
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(c) <= dst.len() &*& is_unicode_scalar_value(c) == true;
//@ ens (dst as *u8)[..dst.len()] |-> ?bs1;
{
    let _s = c.encode_utf8(dst);
    //@ char_utf8_facts(c);
    //@ assert utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c);
    //@ array_join(dst as *u8);
}

unsafe fn enc_len_wrong(c: char, dst: &mut [u8])
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(c) <= dst.len() &*& is_unicode_scalar_value(c) == true;
//@ ens (dst as *u8)[..dst.len()] |-> ?bs1;
{
    let _s = c.encode_utf8(dst);
    //@ char_utf8_facts(c);
    //@ assert utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c) + 1; //~should_fail
    //@ array_join(dst as *u8);
}

fn main() {}
