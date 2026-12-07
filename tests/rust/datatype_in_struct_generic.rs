// See datatype_in_struct.rs. Here the type parameter of a datatype is in the domain of a function, in a struct. It can become the datatype D below.

struct S<T> { a: T }

/*@

inductive G<t> = g(fix(S<t>, bool)); //~should_fail
inductive D = other | mk(G<D>);

fix app(x: G<D>, s: S<D>) -> bool { match x { g(h) => h(s) } }
fix app1(d: D, s: S<D>) -> bool { match d { other => false, mk(x) => app(x, s) } }
fix diag(s: S<D>) -> bool { !app1(s.a, s) }

lem cantor()
    req true;
    ens false;
{
    let s = S::<D> { a: mk(g::<D>(diag)) };
    assert diag(s) == !diag(s);
    if diag(s) {} else {}
}

@*/

fn main() {}
