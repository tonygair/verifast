// `Chars::as_str` (std spec): the remaining string, as in core::str::pattern's CharSearcher::next
// (`iter.as_str().len()` on a `let mut iter = slice.chars()`). A shared reference to a mutable local `Chars` is
// made with `precreate_ref` + `init_ref_readonly` (no ghost code is needed for an immutable local).

fn as_str_len(s: &str) -> usize
//@ req true;
//@ ens result == s.len();
{
    let iter = s.chars();
    iter.as_str().len()
}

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
    let new_len = iter.as_str().len();
    //@ end_ref_readonly(r1);
    match c {
        Some(_) => old_len - new_len,
        None => 0
    }
}

fn as_str_wrong(s: &str) -> usize
//@ req true;
//@ ens result == 0; //~should_fail
{
    let iter = s.chars();
    iter.as_str().len()
}

fn main() {}
