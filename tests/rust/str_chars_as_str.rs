// `Chars::as_str` (std spec): the remaining string, as in core::str::pattern's CharSearcher::next
// (`iter.as_str().len()` on a `let mut iter = slice.chars()`). A shared reference to a mutable local `Chars` is
// made with `precreate_ref` + `init_ref_readonly` (no ghost code is needed for an immutable local).
// The caller needs a read permission for the remaining string, which must be valid UTF-8 (G338; see slice_str_alive.rs).

unsafe fn as_str_len(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    let iter = s.chars();
    iter.as_str().len()
}

/*@

// The first char of non-empty valid UTF-8 fits, and the rest is valid UTF-8.
lem utf8_first_char(w: list<u8>)
    req is_valid_utf8(w) == true &*& w != nil;
    ens 1 <= utf8_seq_len(head(w)) &*& utf8_seq_len(head(w)) <= length(w) &*& is_valid_utf8(drop(utf8_seq_len(head(w)), w)) == true;
{
    match w {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                    } else {
                                        match r2 { nil => {} cons(b3, r3) => {} }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

@*/

// After `next`, the remaining string is shorter by the decoded char's length (CharSearcher::next's finger step).
unsafe fn step(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& bs != [];
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == utf8_seq_len(head(bs));
{
    let mut iter = s.chars();
    //@ let r0 = precreate_ref(&iter);
    //@ init_ref_readonly(r0, 1/2);
    let old_len = iter.as_str().len();
    //@ end_ref_readonly(r0);
    let c = iter.next();
    //@ let r1 = precreate_ref(&iter);
    //@ init_ref_readonly(r1, 1/2);
    //@ let k = utf8_seq_len(head(bs));
    // The remaining string starts after the char, so its permission is split off.
    //@ utf8_first_char(bs);
    //@ array_split(s as *u8, k);
    let new_len = iter.as_str().len();
    //@ array_join(s as *u8);
    //@ append_take_drop_n(bs, k);
    //@ end_ref_readonly(r1);
    match c {
        Some(_) => old_len - new_len,
        None => 0
    }
}

unsafe fn as_str_wrong(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == 0; //~should_fail
{
    let iter = s.chars();
    iter.as_str().len()
}

fn main() {}
