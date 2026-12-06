// `char::encode_utf8` writes ONE UTF-8 sequence: the length its lead byte encodes is the char's length.

unsafe fn enc_len(c: char, dst: &mut [u8])
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(c) <= dst.len() &*& is_unicode_scalar_value(c) == true;
//@ ens (dst as *u8)[..dst.len()] |-> ?bs1;
{
    let _s = c.encode_utf8(dst);
    //@ assert utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c);
    //@ array_join(dst as *u8);
}

unsafe fn enc_len_wrong(c: char, dst: &mut [u8])
//@ req (dst as *u8)[..dst.len()] |-> ?bs0 &*& char_len_utf8(c) <= dst.len() &*& is_unicode_scalar_value(c) == true;
//@ ens (dst as *u8)[..dst.len()] |-> ?bs1;
{
    let _s = c.encode_utf8(dst);
    //@ assert utf8_seq_len(head(char_utf8(c))) == char_len_utf8(c) + 1; //~should_fail
    //@ array_join(dst as *u8);
}

fn main() {}
