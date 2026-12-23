// `for (a, b) in iter::zip(x, y)` with x a `&mut [T]` and y a `&[T]` (std/lib.rsspec, Ch28 H4), and `carrying_add` on u64 and
// u8 (H3). The zip yields min(x.len(), y.len()) pairs: the addresses of the next element of each, once each; then None. The
// caller keeps the permission for the elements: the zip asks for it and gives it back. `carrying_add` returns and says nothing
// about its result. Paths after a panic are checked here.

use std::iter;

// Adds y into x digit by digit, as Ch28's big numbers do: the zip, `carrying_add`, and a write through each `a`.
unsafe fn add_into(x: &mut [u64], y: &[u64]) -> bool
//@ req (x as *u64)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u64>(x as *u64, x.len()) == true &*& [?f](y as *u64)[..y.len()] |-> ?vy;
//@ ens (x as *u64)[..x.len()] |-> ?_ &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let mut carry = false;
    //@ let P = x as *u64;
    //@ let Q = y as *u64;
    //@ let nx = x.len();
    //@ let ny = y.len();
    //@ let m = if nx < ny { nx } else { ny };
    let z0 = iter::zip(x, y);
    //@ array_split(P, m);
    //@ array_split(Q, m);
    //@ close array(P, 0, nil);
    //@ close [f]array(Q, 0, nil);
    for (a, b) in z0 {
        /*@
        req iter |-> ?z &*& std::iter::Zip_len(z) <= m &*& 0 <= std::iter::Zip_len(z) &*&
            std::iter::Zip_a(z) == P + (m - std::iter::Zip_len(z)) &*& std::iter::Zip_b(z) == Q + (m - std::iter::Zip_len(z)) &*&
            P[..m - std::iter::Zip_len(z)] |-> ?_ &*& (P + (m - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?_ &*&
            [f]Q[..m - std::iter::Zip_len(z)] |-> ?w1 &*& [f](Q + (m - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?w2 &*&
            append(w1, w2) == take(m, vy);
        ens iter |-> ?_ &*& P[..m] |-> ?_ &*& (P + m)[..0] |-> ?_ &*& [f]Q[..m] |-> ?w1e &*& [f](Q + m)[..0] |-> ?w2e &*&
            append(w1e, w2e) == take(m, vy);
        @*/
        //@ let k = m - std::iter::Zip_len(z);
        //@ if k == 0 { open array(P, 0, _); open [f]array(Q, 0, _); }
        //@ array_split(P + k, 1);
        //@ open array(P + k, 1, _);
        //@ array_split(Q + k, 1);
        //@ open [f]array(Q + k, 1, _);
        //@ if k == 0 { close array(P, 0, nil); close [f]array(Q, 0, nil); }
        let (v, c) = (*a).carrying_add(*b, carry);
        *a = v;
        carry = c;
        //@ close array(P + k, 1, _);
        //@ array_join(P);
        //@ close [f]array(Q + k, 1, _);
        //@ assert [f]array(Q + k, 1, ?wh) &*& [f]array(Q + k + 1, m - k - 1, ?wt);
        //@ append_assoc(w1, wh, wt);
        //@ array_join(Q);
    }
    //@ open array(P + m, 0, _);
    //@ open [f]array(Q + m, 0, _);
    //@ if m == 0 { open array(P, 0, _); open [f]array(Q, 0, _); } else { array_join(P); array_join(Q); }
    carry
}

// The same over u8 digits, with `!*b` as in `sub`.
unsafe fn sub_into_u8(x: &mut [u8], y: &[u8]) -> bool
//@ req (x as *u8)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u8>(x as *u8, x.len()) == true &*& [?f](y as *u8)[..y.len()] |-> ?vy;
//@ ens (x as *u8)[..x.len()] |-> ?_ &*& [f](y as *u8)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let mut noborrow = true;
    //@ let P = x as *u8;
    //@ let Q = y as *u8;
    //@ let nx = x.len();
    //@ let ny = y.len();
    //@ let m = if nx < ny { nx } else { ny };
    let z0 = iter::zip(x, y);
    //@ array_split(P, m);
    //@ array_split(Q, m);
    //@ close array(P, 0, nil);
    //@ close [f]array(Q, 0, nil);
    for (a, b) in z0 {
        /*@
        req iter |-> ?z &*& std::iter::Zip_len(z) <= m &*& 0 <= std::iter::Zip_len(z) &*&
            std::iter::Zip_a(z) == P + (m - std::iter::Zip_len(z)) &*& std::iter::Zip_b(z) == Q + (m - std::iter::Zip_len(z)) &*&
            P[..m - std::iter::Zip_len(z)] |-> ?_ &*& (P + (m - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?_ &*&
            [f]Q[..m - std::iter::Zip_len(z)] |-> ?w1 &*& [f](Q + (m - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?w2 &*&
            append(w1, w2) == take(m, vy);
        ens iter |-> ?_ &*& P[..m] |-> ?_ &*& (P + m)[..0] |-> ?_ &*& [f]Q[..m] |-> ?w1e &*& [f](Q + m)[..0] |-> ?w2e &*&
            append(w1e, w2e) == take(m, vy);
        @*/
        //@ let k = m - std::iter::Zip_len(z);
        //@ if k == 0 { open array(P, 0, _); open [f]array(Q, 0, _); }
        //@ array_split(P + k, 1);
        //@ open array(P + k, 1, _);
        //@ array_split(Q + k, 1);
        //@ open [f]array(Q + k, 1, _);
        //@ if k == 0 { close array(P, 0, nil); close [f]array(Q, 0, nil); }
        let (v, c) = (*a).carrying_add(!*b, noborrow);
        *a = v;
        noborrow = c;
        //@ close array(P + k, 1, _);
        //@ array_join(P);
        //@ close [f]array(Q + k, 1, _);
        //@ assert [f]array(Q + k, 1, ?wh) &*& [f]array(Q + k + 1, m - k - 1, ?wt);
        //@ append_assoc(w1, wh, wt);
        //@ array_join(Q);
    }
    //@ open array(P + m, 0, _);
    //@ open [f]array(Q + m, 0, _);
    //@ if m == 0 { open array(P, 0, _); open [f]array(Q, 0, _); } else { array_join(P); array_join(Q); }
    noborrow
}

// Refused: nothing is known about the result of `carrying_add`.
fn carrying_add_says_nothing(a: u64, b: u64) -> u64
//@ req true;
//@ ens result == a + b; //~should_fail
//@ on_unwind_ens false;
{
    let (v, _c) = a.carrying_add(b, false);
    v
}

// Refused: the zip needs y's elements (here none of them).
unsafe fn zip_without_y(x: &mut [u64], y: &[u64])
//@ req (x as *u64)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u64>(x as *u64, x.len()) == true;
//@ ens (x as *u64)[..x.len()] |-> ?_;
//@ on_unwind_ens false;
{
    let _z = iter::zip(x, y); //~should_fail
}

// Refused: the zip needs x to be a valid slice.
unsafe fn zip_without_valid(x: &mut [u64], y: &[u64])
//@ req (x as *u64)[..x.len()] |-> ?_ &*& [?f](y as *u64)[..y.len()] |-> ?vy;
//@ ens (x as *u64)[..x.len()] |-> ?_ &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let _z = iter::zip(x, y); //~should_fail
}

// Refused: the zip has as many pairs as the SHORTER slice.
unsafe fn zip_len_is_min(x: &mut [u64], y: &[u64])
//@ req (x as *u64)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u64>(x as *u64, x.len()) == true &*& [?f](y as *u64)[..y.len()] |-> ?vy &*& y.len() < x.len();
//@ ens (x as *u64)[..x.len()] |-> ?_ &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let z = iter::zip(x, y);
    //@ assert std::iter::Zip_len(z) == x.len(); //~should_fail
}

// Refused: an empty zip gives no pair.
unsafe fn zip_ends(x: &mut [u64], y: &[u64])
//@ req (x as *u64)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u64>(x as *u64, x.len()) == true &*& [?f](y as *u64)[..y.len()] |-> ?vy &*& y.len() == 0;
//@ ens (x as *u64)[..x.len()] |-> ?_ &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let mut z = iter::zip(x, y);
    //@ close array(x as *u64, 0, nil);
    let r = z.next();
    //@ open array(x as *u64, 0, nil);
    //@ assert r != std::option::Option::None; //~should_fail
}

// Refused: a pair is made of the elements at the current position, not of later ones.
unsafe fn zip_first_pair(x: &mut [u64], y: &[u64])
//@ req (x as *u64)[..x.len()] |-> ?_ &*& slice_ptr_valid::<u64>(x as *u64, x.len()) == true &*& [?f](y as *u64)[..y.len()] |-> ?vy &*& x.len() == y.len() &*& 0 < y.len();
//@ ens (x as *u64)[..x.len()] |-> ?_ &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let mut z = iter::zip(x, y);
    let r = z.next();
    //@ assert r == std::option::Option::Some(?p) &*& p.0 as *u64 == x as *u64 + 1; //~should_fail
}

// Refused: a zip of two shared slices has no contract (only `&mut [T]` with `&[T]` has one).
unsafe fn zip_two_shared(x: &[u64], y: &[u64])
//@ req [?g](x as *u64)[..x.len()] |-> ?vx &*& [?f](y as *u64)[..y.len()] |-> ?vy;
//@ ens [g](x as *u64)[..x.len()] |-> vx &*& [f](y as *u64)[..y.len()] |-> vy;
//@ on_unwind_ens false;
{
    let _z = iter::zip(x, y); //~should_fail
}

fn main() {}
