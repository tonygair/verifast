// See datatype_in_struct.rs. Here the type argument of the struct is an array of functions.

struct S<T> { a: T }

/*@

inductive F = pk(fix(D, bool));
inductive D = mk(S<[F; 1]>); //~should_fail

fix app(f: F, d: D) -> bool { match f { pk(g) => g(d) } }
fix diag(d: D) -> bool { match d { mk(s) => !app(head(Array_elems::<F, 1>(s.a)), d) } }

lem cantor()
    req true;
    ens false;
{
    let a = Array_of_elems::<F, 1>([pk(diag)]);
    let s = S::<[F; 1]> { a };
    assert diag(mk(s)) == !diag(mk(s));
    if diag(mk(s)) {} else {}
}

@*/

fn main() {}
