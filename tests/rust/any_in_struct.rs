// A datatype that contains a function from `any` cannot be cast to `any`, also if the function is in a type argument of a struct (G385). Otherwise `any`
// contains all functions from `any` to bool, so the cast has no inverse (`cantor`), although it is injective.

struct S<T> { a: T }

/*@

inductive P = p(fix(any, bool));
inductive D = mk(S<P>) | other;

fix app(x: P, a: any) -> bool { match x { p(h) => h(a) } }
fix app1(d: D, a: any) -> bool { match d { mk(s) => app(s.a, a), other => false } }

fix up(a: any) -> any { a }
fix diag(undo: fix(any, D), a: any) -> bool { !app1(undo(a), a) }

lem cantor(undo: fix(any, D))
    req undo(up(mk(S::<P> { a: p((diag)(undo)) }))) == mk(S::<P> { a: p((diag)(undo)) }); //~should_fail
    ens false;
{
    let d = mk(S::<P> { a: p((diag)(undo)) });
    assert diag(undo, up(d)) == !diag(undo, up(d));
    if diag(undo, up(d)) {} else {}
}

@*/

fn main() {}
