// verifast_options{ignore_ref_creation}

// A negative test for the spec of CharIndices::next_back, kept apart from str_char_indices.rs (in that
// file, a should_fail placed after the other ones was not recognized).

// The index from the back is the char's position, not the end of the remaining string.
unsafe fn indices_wrong(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9];
//@ ens [f](s as *u8)[..s.len()] |-> [0x61, 0xC3, 0xA9] &*& result == 3; //~should_fail
{
    let mut it = s.char_indices();
    let (i2, c2) = it.next_back().unwrap_unchecked();
    i2
}

fn main() {}
