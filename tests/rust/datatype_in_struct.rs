// A datatype that contains a function from itself is refused, also if the function is in a type argument of a struct (G385). Otherwise `false` follows.
// This is a type checking error, which ends the checking of the whole file; hence the separate files datatype_in_*.rs and any_in_*.rs. For datatypes that
// are accepted, see datatype_in_struct_ok.rs.

struct S<T> { a: T }

/*@

inductive F = pk(fix(D, bool));
inductive D = mk(S<F>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(g) => g(d) } }
fix diag(d: D) -> bool { match d { mk(s) => !app(s.a, d) } }

lem cantor()
    req true;
    ens false;
{
    let s = S::<F> { a: pk(diag) };
    assert diag(mk(s)) == !diag(mk(s));
    if diag(mk(s)) {} else {}
}

@*/

fn main() {}
