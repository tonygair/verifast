// See datatype_in_struct.rs. Here the struct is the domain of the function, and the datatype is its type argument.

struct S<T> { a: T }

/*@

inductive D = mk(fix(S<D>, bool)); //~should_fail

fix app(d: D, s: S<D>) -> bool { match d { mk(g) => g(s) } }
fix diag(s: S<D>) -> bool { !app(s.a, s) }

lem cantor()
    req true;
    ens false;
{
    let s = S::<D> { a: mk(diag) };
    assert diag(s) == !diag(s);
    if diag(s) {} else {}
}

@*/

fn main() {}
