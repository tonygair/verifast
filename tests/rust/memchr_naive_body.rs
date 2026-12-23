// The byte-by-byte path of core's memchr (library/core/src/slice/memchr.rs, memchr_naive), proved against the contract
// that bin/rust/std/lib.rsspec trusts for core::slice::memchr::memchr: the FIRST index holding `x`, or None.
//
// What is proved here and what is not:
// - memchr_naive's body is the library's, unchanged (its FIXME comment dropped). memchr runs it for slices shorter than
//   2 * size_of::<usize>(), and memchr_aligned runs it for the unaligned head, for the tail, and in const evaluation.
// - NOT proved: memchr_aligned's run-time branch, the word-at-a-time loop. It reads two usize words at a time through
//   `*(ptr.add(offset) as *const usize)` and tests them with contains_zero_byte (`x.wrapping_sub(LO_USIZE) & !x & HI_USIZE != 0`).
//   VeriFast gives a usize read from bytes only the opaque value of_u8s_(bs): nothing links that value to the bytes, so
//   "contains_zero_byte(u ^ repeat_u8(x)) is false, so no byte of the word is x" cannot be proved without a new axiom on
//   of_u8s_ plus a bit-level lemma; align_offset and usize::repeat_u8 have no std spec either.
//   So the std spec trusts that loop as a whole, and only for what the library's own comment says of it ("The runtime
//   version behaves the same as the compiletime version"): the first index, as here.

/*@

// Proved, not trusted.
lem mem_take_plus_one<t>(x: t, i: i32, bs: list<t>)
    req 0 <= i &*& i < length(bs);
    ens mem(x, take(i + 1, bs)) == (mem(x, take(i, bs)) || nth(i, bs) == x);
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i != 0 {
                mem_take_plus_one(x, i - 1, bs0);
            }
        }
    }
}

@*/

// `unsafe` is added (the library's is safe) so that the contract is checked against the body only, not against the type.
const unsafe fn memchr_naive(x: u8, text: &[u8]) -> Option<usize>
//@ req [?f](text as *u8)[..text.len()] |-> ?bs;
/*@
ens [f](text as *u8)[..text.len()] |-> bs &*&
    match result {
        Option::None => !mem(x, bs),
        Option::Some(i) => 0 <= i &*& i < text.len() &*& nth(i, bs) == x &*& !mem(x, take(i, bs))
    };
@*/
//@ on_unwind_ens false;
{
    let mut i = 0;
    //@ assert [?q]lifetime_token(?fl);

    while i < text.len() {
        //@ inv [q]lifetime_token(fl) &*& [f](text as *u8)[..text.len()] |-> bs &*& i <= text.len() &*& !mem(x, take(i, bs));
        if text[i] == x {
            return Some(i);
        }
        //@ mem_take_plus_one(x, i, bs);
        i += 1;
    }
    //@ assert length(bs) == i;
    //@ assert take(length(bs), bs) == bs;

    None
}

// MUST FAIL: a loop that keeps going and returns the LAST match does not meet the contract.
const unsafe fn memchr_last(x: u8, text: &[u8]) -> Option<usize>
//@ req [?f](text as *u8)[..text.len()] |-> ?bs;
//@ ens [f](text as *u8)[..text.len()] |-> bs &*& match result { Option::None => !mem(x, bs), Option::Some(i) => 0 <= i &*& i < text.len() &*& nth(i, bs) == x &*& !mem(x, take(i, bs)) }; //~should_fail
//@ on_unwind_ens false;
{
    let mut i = 0;
    //@ assert [?q]lifetime_token(?fl);
    let mut r = None;
    while i < text.len() {
        //@ inv [q]lifetime_token(fl) &*& [f](text as *u8)[..text.len()] |-> bs &*& i <= text.len() &*& match r { Option::None => !mem(x, take(i, bs)), Option::Some(j) => j < i &*& nth(j, bs) == x };
        if text[i] == x {
            r = Some(i);
        }
        //@ mem_take_plus_one(x, i, bs);
        i += 1;
    }
    //@ assert length(bs) == i;
    //@ assert take(length(bs), bs) == bs;
    r
}

// MUST FAIL: a loop that stops one byte early misses a match in the last byte, and says None.
const unsafe fn memchr_short(x: u8, text: &[u8]) -> Option<usize>
//@ req [?f](text as *u8)[..text.len()] |-> ?bs;
//@ ens [f](text as *u8)[..text.len()] |-> bs &*& match result { Option::None => !mem(x, bs), Option::Some(i) => 0 <= i &*& i < text.len() &*& nth(i, bs) == x &*& !mem(x, take(i, bs)) }; //~should_fail
//@ on_unwind_ens false;
{
    if text.len() == 0 {
        return None;
    }
    let mut i = 0;
    //@ assert [?q]lifetime_token(?fl);
    while i < text.len() - 1 {
        //@ inv [q]lifetime_token(fl) &*& [f](text as *u8)[..text.len()] |-> bs &*& i <= text.len() - 1 &*& !mem(x, take(i, bs));
        if text[i] == x {
            return Some(i);
        }
        //@ mem_take_plus_one(x, i, bs);
        i += 1;
    }
    None
}

fn main() {}
