// See datatype_in_struct.rs. Here the struct is the type argument of a Rust enum.

pub struct S<T> { a: T }
pub enum E<T> { A(S<T>), B }

/*@

inductive F = pk(fix(D, bool));
inductive D = mk(E<S<F>>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(g) => g(d) } }
fix neg(e: E<S<F>>, d: D) -> bool { match e { E::A(s) => !app(s.a.a, d), E::B => true } }
fix diag(d: D) -> bool { match d { mk(e) => neg(e, d) } }

lem cantor()
    req true;
    ens false;
{
    let s = S::<F> { a: pk(diag) };
    let s2 = S::<S<F>> { a: s };
    let d = mk(E::A::<S<F>>(s2));
    assert diag(d) == !diag(d);
    if diag(d) {} else {}
}

@*/

// Without a use in a fn, VeriFast doesn't see E.
fn use_e(_e: *const E<u8>)
//@ req true;
//@ ens true;
{}

fn main() {}
