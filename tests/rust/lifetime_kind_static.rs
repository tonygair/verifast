// See lifetime_kind_struct.rs. The comparison of types in expressions ignores lifetimes, so S<'static> was the same type as S<D>.

struct S<T> { a: T }

/*@

inductive D = mk(fix(S<'static>, bool)); //~should_fail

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
